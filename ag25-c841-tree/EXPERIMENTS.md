# c841 engine experiments (2026-12-20), so other agents can reuse the results

## Round 1: pairs2 -> pairs3 (deployed 08:50)
- The LP matrix moved to shared memory, and workers stopped rebuilding it on every solve (pairs2 rebuilt it per call through
  hstack). RSS per worker: 820 -> 205 MB.
- Certificates per second, 12 workers: about 2 -> about 8.
- Uniform random uncovered pair instead of random row: 112 -> 209 fresh pairs per certificate (side test, same snapshot).
- Single-instance lock (engine.lock). The overnight slowdown was a duplicate engine: a kill script that matched substrings
  killed its own shell. 27 interleaved certificate lines were quarantined.
- Independent cross-check: 200 new certificates have equal refuted-pair counts under check_tree's construction (0 mismatches).

## Round 2 (deployed 09:40)
Profile of one single-pair LP (about 1.4 s, about 20 column-generation rounds): HiGHS re-solve 0.78 s, K@Y 0.34 s, selection 0.25 s.
| idea | result |
|---|---|
| whole-row LP (slot 1 ranges over all uncovered partners of the row) | FAIL: 18/18 rows give LP 1.001-1.034, even rows with 3 partners left; leftover pairs sit at the edge of the threshold |
| warm-start the row pool from the previous LP | FAIL: 7.8 rounds but 3.7 s/LP, and one non-optimal value (0.54 off) |
| argpartition top-60 instead of a full argsort | +11% LP speed, identical values (deployed) |
| 150 / 300 rows per round; float32 pricing | no gain (1.30 / 1.58 / 1.33 s) |
| targeting, single LP on one snapshot (fresh pairs/cert) | uniform-pair 138, rf^2 182, top-200 rows 205, nearest-to-last-cert 106 |
| targeting, 8 parallel workers, 5 min from one snapshot | pair 167,907 pairs; top 181,219 (+8%); **rf^2 190,897 (+14%, deployed)** |
Lesson: isolated per-LP gains shrink under parallel load (top-rows +49% isolated, +8% parallel), because simultaneous solves on the
same rows overlap. rf^2 sampling spreads the load and wins. Workers 20 -> 22 (CPU had headroom).

## Watch
Depth-3 sweeper (hard3.py: single process, old LP code) closes about 1 hard pair/min and new hard pairs arrive at about the same rate.
If the backlog (hard.jsonl minus done3.jsonl) grows past about 30, parallelize it with the pairs3 shared-memory LP.

## Round 3 (10:30): parallel depth-3 sweeper
Backlog reached 84 (hard pairs arrive about 2.5/min with rf2 targeting). hard3p.py: pairs3 shared-memory LP, 6 workers, one pair per worker,
same rule and files as hard3.py. Validation: two pairs re-swept give the same certificate counts as hard3 (33, 39), about 25 s per pair vs about 60 s single.

## Round 4 (11:00): the remaining "theoretical" ideas, all measured, none deployed
- Tighter free-slot bound (top-5 distinct scores instead of 5 x max): INVALID for this row. The statement says "ten more nonempty
  maximal closed zero boxes" with no distinctness, and repeats can help (they raise row/column degrees toward the quota of 3).
- Coverage-aware certificates: second LP, min sum of hinge shortfalls over sampled uncovered pairs while the target stays refuted
  with margin (1-v)/2 (expC.py, expC2.py in v2/c841side):
  - global rf^2 sample of 300 pairs: 47 vs 75 fresh pairs/cert (plain), plus 2.5 s extra per LP;
  - local sample (target's row + column): 57 vs 70.
  Lesson: the plain LP's max-margin certificate for the target is already a strong proxy for refuting its neighbours;
  trading target margin for sampled pairs loses.
- End-game crossover (depth-2 vs going straight to depth-3): depth-2 about 39 fresh pairs/s/worker (70 per 1.8 s LP); depth-3
  about 0.04 pairs/s/worker (about 40 certificates per pair). No crossover in sight; keep depth-2 until done.
Remaining lever for future trees (not this one): choose the branching slot pair whose pair count x LP weakness is smallest
before starting. At 97% that cannot help c841.

## Round 5 (12:10): independent checker speedups (check_tree.py; semantics unchanged)
- Profile per certificate: K@Y 21.5 ms, threshold+sort 3.3 ms, marking 4.8 ms. Y is about 60% nonzero, so a column-sliced product
  is slower (34.5 ms).
- Batched products (K @ [64 certificates]) read K once per batch: 3.5 ms/cert instead of 19.6 (5.5x), identical integers.
- Depth-2 validation: old and new checkers on the same 20,000 certificates give the same unrefuted count (149,336,693).
- Depth-3 batched per pair: 0 disagreements over 381 hard pairs; 359 s -> 132 s.
- Shards are configurable (CHECK_SHARDS). The finding's check script is staged as reads/c841bc0b6125_check.py.pending, so the hourly
  sentinel does not run a failing check while the tree is in progress. Steps: FINISH.md.

## Round 6 (14:35): column dominance (classical set-cover preprocessing), deployed
- act(B) = coordinates with need > 0 that box B hits. If B and B2 hold the same mark and act(B) ⊇ act(B2), swapping B2 -> B in any
  completion keeps it valid (coverage and needed degrees are monotone; the mark stays covered; no closed box holds two marks, which
  the checker asserts). So refuting (.., B) refutes (.., B2).
- About half the candidates are dominated: 12,723/25,198 (mark 0) and 12,652/25,198 (mark 1). Undominated x undominated = 156M of
  the 635M pairs.
- Certificate coverage is already closed under dominance (scores are monotone because Y >= 0 and Y = 0 off the active coordinates),
  so the closure adds pairs only below proved hard pairs. The gain is in targeting: 8.84M of the 11.5M leftover pairs need LPs
  (-23%). Engine: pairs3.py --dominance.
- Checker: complete dominator lists (ties included), then one pass over slot 1 and one over slot 0, after depth-3 verification.
  The link counts match an engine-side computation exactly (26,282 + 24,829).
- Also checked: no closed box contains two of the five marks, so the five mark slots are five distinct boxes (now an assertion in
  check_tree.py).

## Round 7 (15:15): guard + whole-case obviation probe
- Engine guard: if a rounded certificate misses its own target pair (LP just below 1), that pair goes to depth 3 instead of being
  retried. Otherwise a tail made only of such pairs would loop forever. Observed rate so far: 0 in thousands of certificates.
- Whole-case obviation probe: dominance holds for every slot, so a direct integer model of the whole case may restrict each slot to
  undominated boxes. Result: all 360,905 boxes have distinct active projections, and 190,204 are undominated for the free slots
  (about the 190k-box model wise-comet reports running out of memory on in the row thread). Mark slots: 12,475 / 12,546 / 12,818 /
  16,638 / 16,750 undominated of 25,198. Not enough to make a whole-case MIP tractable on a laptop; the tree stays the route.

## Round 8 (15:20): solver options and dispatch
- HiGHS options on 14 identical LPs: default 1.59 s; presolve off 1.71; presolve off + dual simplex 1.54 (noise-level);
  primal simplex 4.53; IPM 4.23. Defaults kept.
- Dispatch: the batch loop waited for all 2 NW LPs before submitting more, so workers that finished early idled (CPU 73%, cores at
  30-40%). Pipeline: keep about 2 NW LPs in flight, handle each result when ready, refill in chunks of NW/2 (each refill recounts the
  79 MB coverage map, so per-result refills would bottleneck the parent). A/B, 8 workers, 4 min from one snapshot: batch 19,516
  pairs vs pipeline 23,698 (+21%). Deployed; CPU 73% -> 78%.

## Round 9 (15:45): what a counting argument would need (and the first level fails)
- Any linear counting argument (weights on cells/rows/columns, a box-score bound) is a feasible dual of the LP, so it cannot beat
  the LP bound (9.18 boxes for this case). A productive argument must use integrality.
- Local excess through a point: e(p) = min over >= 3 closed boxes through p covering its 24 missing lines of (sum |C_k|) - 24.
  Computed exactly (MIP over 97,975 boxes through point 0): e = 0. Through a line (78,985 boxes, 20 points): e' = 0. Three boxes can
  split the lines of a point exactly, so plain point/line double counting gives nothing (localexcess.py).
- Next level (planned after c841): a configuration LP (Gilmore-Gomory style), with variables = exact local configurations at
  point-line pairs or whole parallel classes, tied to shared box counts. It is at least as strong as the plain LP and is the
  systematic form of a counting proof. Try it first on the unconstrained plane (one symmetric local problem) to see whether
  integrality bites at that level.

## Round 10 (18:50-19:40): Arc B580 GPU solver (Sam lifted the GPU restriction)
- torch 2.15 XPU works. Prototype (c841side/gpu/gpulp.py): batched smoothed-max + Adam on the weighted simplex, dense K (N x 269) on
  the GPU. fp32, B=512, 1500 iters: 0.21 s/LP, 487/512 pairs with v < 1 (exact HiGHS: all). GPU certificates cover 0.63x the new
  pairs of exact ones (11 vs 18 per certificate): about +25% on top of the 22-worker CPU engine. PrimeGrid on/off made no difference
  (compute-bound).
- GPU-seeded HiGHS (top-30 boxes per block from the GPU dual): 1.8x faster exact LPs (13.7 rounds vs 19).
- Matmul micro-benchmark: fp32 13 TF; fp16/bf16 need the 269 coordinates padded to 272 (odd sizes leave the matrix units):
  then 47-77 TF. Unpadded fp16 is slow (the first fp16 test never finished).
- Profile: the matmuls are only ~16 of ~70 ms per fp32 iteration; the full-length smoothed max dominates. Wrote the active-set
  version solve2 (full scoring every R iterations, top-T boxes per pair and block in between, bmm), not yet measured.
- GPU FAULT: after the unpadded fp16 run, every XPU reduction over ~1e6+ elements fails with "Data corruption detected" (sum, max,
  logsumexp; topk and cumsum still work), in fresh processes too; later even small jobs hang. No driver event logged; moving the
  NEO kernel cache aside and switching the Level Zero adapter did not help. Needs a graphics-driver reset (Win+Ctrl+Shift+B) or
  reboot; no admin rights in this session. PrimeGrid GPU left suspended so it does not compute on a faulty device.
- Ready to deploy after a reset: c841side/gpu_worker.py (reads cov.npy snapshots, writes certs_gpu.jsonl) and the ingesting
  pairs3.py (re-verifies each GPU Y exactly, single writer of certs2.jsonl).

## Round 11 (21:25-21:35, after the reboot; driver unchanged: 32.0.101.9175, installed Nov 30)
- The reboot cleared the GPU fault (no new driver was installed): sum and max over 1e6 and 1e7 elements are correct again.
- Active-set solve2 (R 100, T 256, fp32, B 512): 0.072 s/LP but 0/512 certificates below 1. Do not use it as written.
- Fixed variant (gpu/diag.py: union of the last two refreshes, R 10-20, T 64-128, lr decay .03 -> .002, best value over refreshes),
  B 64: 59-60/64 below 1, median v 0.987 (trusted solve: 61/64, median 0.976). Time per iteration ~32 ms at B 64, probably host dispatch
  under a loaded CPU, so larger batches should be tested before deciding. Certificate yield not yet measured.
- Deployed: gpu_worker.py with the trusted fp32 solve (B 512, 1500 iterations, above-normal priority) under run_gpu.sh, and the
  ingesting pairs3.py (previous engine kept as pairs3_cpuonly_dec20.py). Stop the GPU side: touch GPU_STOP.

## Round 12 (21:40-21:55): warm-started active-set GPU solver, deployed (gpu_worker2.py, gpu/lab/{lab,gen}.py)
Lab yield = fresh undominated pairs per GPU second on a frozen snapshot, 512 pairs per batch, marking excluded.
| method | s per 512 | fresh/cert | pairs/s |
|---|---|---|---|
| cold active set, 800 it | 3.3 | 2.9 | 408 (raw snapshot) |
| warm, lr .02, tau0 1e-3, 300 it | 1.8 | 4.8 | 976 (raw snapshot) |
| warm, lr .05, tau0 3e-3, 300 it | 1.8 | 6.0 | 1711 (recent certificates applied first) |
| same, 600 it | 3.1 | 9.0 | 1485 (recent certificates applied first) |
| same, 1000 / 1500 it | 5.0 / 7.4 | 10.4 / 10.7 | 1065 / 736 (raw snapshot) |
| lr .1 with R 20, 1000 it | 3.9 | 8.0 | 17: FAILS, 8/512 valid (candidate sets go stale) |
- Warm start: score the pair against a bank of 8192 recent certificates (0.3 s for all 512) and start from the best one's Y, mixed with 2% uniform.
  tau0 0.01 forgets the start (414/512 valid against 503 at 3e-3).
- Depth 3 on the GPU (three fixed boxes): the bank also warm-starts these; median v 0.93-0.95, so they are easy. 88-91 pairs/min against about 7/min
  for 10 CPU processes; 37 certificates/pair after a greedy selection. Separate scipy check (gpu/lab/vd3.py): 40 pairs, 1552 certificates, 0 failures.
- Marking became the bottleneck: marklib.py (batched, threads own disjoint rows) 4.3 ms/cert against 41.6 on the loaded machine; coverage bits and
  thresholds identical on 256 certificates.
- Lesson: floating-point GPU search + exact integer verification is safe, since a poor GPU answer only wastes time. Judge a solver by verified
  progress per second, not LPs per second: the earlier 3x faster solve2 produced nothing.
- Lesson: a reused parser measured across an engine restart and reported 163 pairs/s; always cut the window at the restart.

## Round 13 (22:15-22:30): lossless reductions, pipelining, checker made to fit (gpu_worker3.py, gpu/lab/fast.py, check_tree.py v5)
- Maxima over undominated boxes only (190,204 of 360,905; mark lists 12.8k/16.6k/16.8k of 25k): identical maxima on 256 random Y, 1.6x faster (400 it, B 512: 1.97 -> 1.21 s).
  GPU computes the dominance in 12.5 s; the counts match the CPU computation of Round 7.
- Hand-derived gradient + in-place Adam instead of autograd: 1.12 s for the same 400 it. Together 1.75x at equal certificate quality.
- Marking on its own thread while the GPU solves (numba nogil; one lock, since the workqueue threading layer is not reentrant).
- Production: engine about 950 pairs/s over 90 s once the depth-3 backlog was gone (about 100 CPU-only at 21:26, 485 with worker v2). Depth 3: 115-134 pairs/min.
- T 32 instead of 64: no faster at 400 it and weaker certificates (v .985 against .980). 1500 it: only 4% more yield per certificate than 1000.
- Checker: depth 3 was serial and would have overrun the 1450 s limit (381 pairs took 132 s; about 7000 expected). Now sharded, marks only undominated rows and
  columns, and shards share the saved model (about 600 MB each). Tests: refuted set on undominated pairs identical to v3; a proof with one certificate removed is
  rejected (23 of 24). On UNFINISHED trees v5 reports more pairs left than v3, as expected: dominated pairs count only through the swap rule.
- Mistake: running three checkers beside the engine took RAM to 87% and tripped the engine's guard (2 min lost). Measure memory per process before running side by side.

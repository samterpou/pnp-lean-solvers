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

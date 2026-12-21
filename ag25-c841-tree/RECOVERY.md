# c841 recovery: what to do if the finish does not come out clean

Written 2026-12-20 23:30 while the engine was still running, so the next operator (or Sam in the morning)
does not have to re-derive it. Companion to FINISH.md.

**Rule that overrides everything here: only hand in a tree that `check_tree.py` passes.** If a gap cannot be
closed, leave the row untaken and write up where it stands. A late proof is recoverable; a wrong
impossibility claim on the board is not.

## Failure mode 1: `gpu3_fail.jsonl` appears (the likely one)

`gpu_worker3.py` does depth 3 on the GPU with 12 rounds of float LP. If some mark-2 box is still unrefuted
after those rounds it writes the pair to `gpu3_fail.jsonl`, logs `depth3 FAIL`, and **permanently drops the
pair from its backlog** (`backlog()` skips everything in that file).

Consequences to know:
- It does **not** write `hard4.jsonl`, so `finish_watch.py` never reports `NEED_DEPTH4`.
- The pair stays in `hard.jsonl` and never reaches `done3.jsonl`, so `finish_watch`'s `hard <= d3` is never
  true and it waits forever. **A depth-3 failure looks like a hang, not an error.**

This is a float-search failure, not evidence that depth 4 is needed. Fix with the exact CPU sweeper:

    cd work/v2/c841
    touch GPU_STOP                 # hard3.py and gpu_worker3.py both append to certs3/done3: never run both
    python hard3.py                # picks up exactly the pairs in hard.jsonl missing from done3.jsonl

`hard3.py` uses exact HiGHS per (k0,k1,k2) and writes `hard4.jsonl` **only** when a k2's own exact LP is >= 1,
which is a genuine depth-4 need. It loops forever once the queue is empty (sleeps 120 s), so stop it by hand
when `done3.jsonl` covers `hard.jsonl`, then re-run `export_tree.py` and the check. Roughly 60 s per pair
single-process; `hard3p.py NW` is the parallel version of the same rule if there are many.

## Failure mode 2: `TREE_CHECK_FAILED`

Read `check_final.log` first: it prints the unrefuted count per shard and the depth-3 tally.

- **Unrefuted depth-2 pairs left.** Usually the coverage map drifted from the certificate files rather than a
  real gap (the engine marks incrementally). Rebuild it from every certificate and let the engine close the
  remainder: `python rebuild_cov.py`, then restart `run_pairs3b.sh`.
- **Hard pairs not fully refuted at depth 3.** Treat as failure mode 1 for those pairs.
- **Timeout past 1450 s.** Raise `CHECK_SHARDS` (24 logical CPUs, about 600 MB per shard, 31 GB RAM: 14 is
  safe only with the engine stopped). Do not relax the claim to make it fit.

## Failure mode 3: `NEED_DEPTH4` (least likely)

A real depth-4 need: some (k0,k1,k2) triple is not refutable by a single dual certificate. Depth 4 would sweep
mark-3 boxes under that triple, by the same rule with one more fixed slot. No depth-4 sweeper exists yet;
`hard3.py` is the template. Tell Sam before starting one: it is a new multi-hour run, not a repair.

## Health signals while it runs

| signal | meaning |
|---|---|
| `pairs3.log` last line older than ~15 min | engine wedged; `run_pairs3b.sh` restarts after a RAM pause, give it 10 min |
| `gpu_worker.log` older than ~20 min | GPU worker wedged; `run_gpu.sh` gives up after 5 quick failures |
| `gpu3_fail.jsonl` exists | failure mode 1 |
| `status` printed is not `DONE` | `PAUSED` = RAM guard (auto-restart), `time limit` not possible (MINUTES defaults to 1e9) |

The XPU "Data corruption detected" fault that hit on 2026-12-20 came after an **unpadded fp16** run. The worker
is fp32 only. If it returns, a reboot clears it (a driver reinstall is not needed).

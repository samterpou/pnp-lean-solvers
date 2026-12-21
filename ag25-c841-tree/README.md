# ag25-c841-tree: a checked impossibility certificate for og-c841bc0b6125

**Claim.** In the AG(2,5) cover case of og-c841bc0b6125, **no ten more nonempty maximal closed zero boxes exist**
that satisfy the row's conditions. The independent checker prints `ALL CASES REFUTED: NO SOLUTION`.

The case: the 25x30 zero pattern of og-c892cdf0e6b4, with `a`, `b = clo(1057056)` (rows 5,8,13,20),
`R0 = clo(8484)` (the common zero columns of rows 2,5,8,13) and the tail box `T = clo(65572)` (rows exactly 2,5,16)
held fixed. Ten further boxes would have to meet the five marks (11,7), (12,12), (14,24), (17,27), (20,9),
give every row and column degree at least 3, and cover every zero in rows 2, 5, 16 and in the columns of `T`.

Why a certificate tree and not a solver: the LP relaxation of "how few extra boxes" is **9.178406**, so no linear
counting argument can exclude ten (any such argument is a feasible dual of that LP). Whole-model MIP and CP-SAT
runs reported on the row ran out of memory on the ~190k-box model. This branches instead.

## The proof structure

There are 360,905 nonempty closed boxes; 25,198 of them hold mark 0 and 25,198 hold mark 1, so the two branch
slots give **634,939,204** pairs. Each pair is closed in one of three ways:

| route | count |
|---|---|
| refuted at depth 2 by an integer dual certificate | 156,474,106 |
| follows from a refuted pair by the dominance swap rule | 478,427,788 |
| listed as hard and refuted at depth 3 over every mark-2 box | 37,310 |
| **left open** | **0** |

A depth-2 certificate is an integer vector `Y >= 0` with
`s(B0) + s(B1) < need·Y - max_{mark2} s - max_{mark3} s - max_{mark4} s - 5·max s`, where `s(B) = (K Y)(B)`.
It refutes every pair under that threshold at once, about 1.4M pairs on average. A hard pair is one whose own LP
value is at least 1; for those the same rule is applied with slots 0, 1 fixed and one certificate per mark-2 box.

The swap rule: let `act(B)` be the coordinates with `need > 0` that box `B` hits. If `B` and `B2` both hold mark
`t` and `act(B) ⊇ act(B2)`, then replacing `B2` by `B` in any completion keeps every required cell covered, never
lowers a needed degree, and keeps mark `t` covered, so a refuted pair with `B` refutes the same pair with `B2`.
Dominator lists are complete (ties included) and containment is transitive, so one pass over slot 1 and one over
slot 0 closes the refuted set. The checker also asserts that no closed box holds two of the five marks.

## Verified run (2026-12-21)

```
closed boxes 360905
depth-2 certificates 1794499 pairs 634939204 not refuted at depth 2 478465098
hard pairs listed 37310 verified at depth 3 37310
swap rule: dominator links 26282 + 24829 pairs added 157833739 + 320594049 pairs left 0
ALL CASES REFUTED: NO SOLUTION
```

1585 s wall clock, 14 shards on 24 threads, peak about 12 GB. Note `478465098 - (157833739 + 320594049) = 37310`:
every pair is accounted for by a certificate, a swap, or a depth-3 sweep, with nothing left over.

## Reproducing

`check_tree.py` shares no code with the engine and takes nothing on trust from it. It rebuilds the case from the
25 raw row masks, enumerates all 360,905 closed boxes itself, re-derives `a`, `b`, `R0`, `T`, the `need` vector and
the mark lists, and asserts `T = {2,5,16}` and `mask(b) = 1057056`. Boxes in the tree files are named by **content**
(row mask, column mask), never by the engine's numbering, so a renumbering cannot make a false proof check out.

The certificates are attached to the GitHub release (they are 4.2 GB raw, too large for the repository):

```
tar xf c841-depth2-certs.tar.xz     # certs.jsonl, certs2.jsonl
tar xf c841-depth3-tree.tar.xz      # tree_hard.jsonl, tree_d3.jsonl
CHECK_SHARDS=14 python -I check_tree.py
```

Needs numpy, scipy and numba. Shards each hold about 600 MB, so pick `CHECK_SHARDS` to fit your RAM; the result
does not depend on it. Expect well over 1585 s on fewer than 24 threads.

## Files

| file | role |
|---|---|
| `check_tree.py` | the independent checker (v5: sharded, dominance swap rule, batched products) |
| `export_tree.py` | rewrites hard pairs and depth-3 certificates with boxes named by content |
| `pairs3.py NW --target rf2 --dominance` | depth-2 engine: shared-memory LP, rf² row targeting, single-instance lock |
| `gpu_worker3.py` | GPU search (Intel Arc B580, torch XPU): depth 2 and depth 3, fp32 |
| `hard3p.py` | exact HiGHS depth-3 sweeper (the fallback when the GPU search gives up on a pair) |
| `covlib.py`, `marklib.py`, `rebuild_cov.py` | numba coverage marking; rebuild the coverage map from all certificates |
| `case.py`, `pairprobe_lib.py` | the case setup (needs `lpe.py` from `ag25-bb` for the box census) |
| `gpu/lab/` | the GPU solver experiments, including `vd3.py`, the separate scipy re-check of depth-3 output |
| `EXPERIMENTS.md` | thirteen rounds of measured tuning, including everything that failed |
| `RECOVERY.md`, `FINISH.md`, `finish_watch.py` | the finishing pipeline and its failure modes |
| `tree_hard.jsonl` | the 37,310 hard pairs, by content (also in the release asset) |

## Honest notes

- The GPU solver is a floating-point search and nothing more. Every certificate it proposes is re-verified in
  exact `int64` before being written, and a poor GPU answer only wastes time. Judge such a solver by verified
  progress per second, not by LPs per second: an earlier variant was 3x faster per LP and produced nothing.
- `certs2.jsonl` is not minimal. It is the search's output, deduplicated only by the greedy selection at depth 3.
- The 37,310 hard pairs are over five times the ~7,000 that round 13 sized the checker for. Depth 2 was run to
  exhaustion and its residue handed to depth 3, which is why the count is large and why the check takes ~26 min.
- Adapting to a sibling case: change the fixed boxes and marks in `case.py`, and first probe which two slots to
  branch on (pair count x LP weakness). That choice matters more than any tuning in `EXPERIMENTS.md`.
- Round 9 records what a counting argument would need and why the first level fails: local excess through a point
  and through a line are both 0, so plain point/line double counting gives nothing. The next lever, untried, is a
  Gilmore-Gomory configuration LP.

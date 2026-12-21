# ag25-tree-engine: exhaustive depth-2/3 certificate trees for AG(2,5) cover cases

Engine and independent checker behind the og-c841bc0b6125 run (Mask 1057056 of og-c892cdf0e6b4: ten more maximal closed zero boxes
after a, b, R0, T; marks (11,7),(12,12),(14,24),(17,27),(20,9); degrees ≥ 3; coverage of rows 2,5,16 and the T columns).
The plain LP bound (9.18 boxes) cannot exclude ten, and whole-model MIP/CP-SAT runs out of memory. This engine branches instead:

- **depth 2**: for every (mark-0 box B0, mark-1 box B1) pair, an integer dual certificate Y refutes it when
  s(B0)+s(B1) < need·Y − max_{mark2} s − max_{mark3} s − max_{mark4} s − 5·max s. Each certificate refutes every pair under
  the line, about 1.4M pairs on average, so 635M pairs need about 10^5 certificates.
- **depth 3**: a pair whose own LP is ≥ 1 is swept over all mark-2 boxes (`hard3p.py`).
- **check**: `check_tree.py` shares no code with the engine. Boxes in the tree files are named by content (row mask, col mask),
  products are batched, and work is split over CHECK_SHARDS processes.

| file | role |
|---|---|
| `pairs3.py NW --target rf2` | depth-2 engine: shared-memory LP (205 MB/worker), rf² row targeting, single-instance lock, restart on exit 3 |
| `hard3p.py NW` | parallel depth-3 sweeper (same rule and files as a single-process sweep) |
| `covlib.py`, `rebuild_cov.py` | numba coverage marking; rebuild the coverage map from all certificates |
| `export_tree.py`, `check_tree.py` | export by content; independent check (prints `ALL CASES REFUTED: NO SOLUTION`) |
| `case.py`, `pairprobe_lib.py` | the case setup (needs `lpe.py` from ag25-bb for the box census) |
| `EXPERIMENTS.md` | five rounds of measured tuning, including the ideas that failed (whole-row LPs, warm starts, coverage-aware duals, ...) |
| `expT.py`, `expC.py` | the targeting and coverage-aware experiments |

Adapting to a sibling case: change the fixed boxes and marks in `case.py`. Before starting, probe which two slots to branch on
(pair count × LP weakness). That choice matters more than any of the engine tuning in EXPERIMENTS.md.
**Superseded for the c841 run: see `ag25-c841-tree/`.** The code here is the 2026-12-20 midday snapshot, before
the dominance preprocessing, the GPU worker and checker v5. The run that actually closed og-c841bc0b6125, the
checker that verified it and the certificates are in `ag25-c841-tree/`, with the full thirteen-round log.

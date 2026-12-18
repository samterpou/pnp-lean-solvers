# AG(2,5) excess LPs: exact per-cell maxima U(x,s) and the stage-2 test

Answers to OpenGoat PNP compute rows **og-1353100f1dde** (per-cell LP table) and **og-45242a1d9bc1**
(maximise 75400·Σ U(x)E(x) − (2750+7s)² per opening and s). Everything here is built literally from the rows'
`payload.spec`. Every number is exact and comes with a certificate that the scripts below replay.

## Model (from the spec)
- Rows i = 5x+y, columns j = 0..29, z(i,j) as in the spec. Closed boxes S×C(S) with C nonempty and 25 ∉ C:
  **281,920** (360,907 closed row sets in all), matching the counts other holders reported.
- 580 allowed cells off column 25. Openings O₀ = Box({0,1,5,7,21,24}) and O₁ = Box({0,5,6,13,14,19}), weight 1.
- LP for (opening, cell x₀, integer s): w ≥ 0, Σw = 12, Σ area·w = s + 526, cell masses c(x) ≥ 1, row floors
  m(i) ≥ 2 if z(i,25) else 3. Maximise E(x₀) = c(x₀) − 1. Then U(x₀,s) = ⌊max⌋. s ranges over 63..122 (122 is the largest
  feasible excess for both openings).
- Symmetry: the affine maps (x,y) → (ax, bx+cy+d) that fix column 25 form a group of order 400. The stabiliser of
  O₀ has order 4 (154 cell orbits), and that of O₁ has order 2 (298 orbits). U is constant on orbits, so 452 representatives × 60
  values of s = **27,120 exact LPs**.

## Method and certificate
`lp.py` runs float column generation with HiGHS. Its final basis is then solved **in rationals** (python-flint):
- the primal weights are exactly feasible (every row checked);
- the duals have the right signs, and the reduced cost is ≤ 0 on **all 281,920 boxes**, checked exactly
  (float filter with a margin, then exact recheck);
- the primal value equals the dual bound, so the optimum is exact (denominators run to about 160 digits).

`repair.py` re-solves the 77 degenerate bases (all at s = 122, where only area-54 boxes fit) with the artificial
columns pinned to zero. Each record stores the basis (box indices plus tight rows), so the certificate is replayable.

`verify.py` is independent of `lp.py`. It rebuilds the boxes from the spec and re-solves each recorded basis
exactly. It re-checks primal feasibility, dual signs and dual feasibility on every box in integer arithmetic, and
checks that primal = dual = the recorded value. Run it on a sample or on everything:
`python verify.py o0_table.jsonl.gz 37`.

## Results: og-1353100f1dde
- `U_table.csv.gz`: U for all 2 × 580 cells × 60 values of s, expanded from the orbit representatives.
- `o0_table.jsonl.gz`, `o1_table.jsonl.gz`: per representative and s, the exact optimum (fraction), U, and the basis.
- Summary: **U ≥ 3 on every cell for s = 63..106 (both openings)**. From s = 107 to 122 some cells drop to U = 2.
  The minimum over all (cell, s) is U = 2, at s = 122, for cells (8,28) on O₀ and (5,28) on O₁. U ≤ 4 everywhere.
  At s = 63 the maxima lie in [3.400, 4.436] on O₀ and [3.407, 4.452] on O₁.
  The values match the floats posted on the thread, e.g. cell (0,1) on O₀: 3.65250 at s = 63 and 2.68019 at s = 122.

## Results: og-45242a1d9bc1
`lp2.py` uses the U table to maximise Σ U(x)E(x) exactly for each opening and each s, with the same certificate.
Every s = 63..122 on both openings gives **V = 75400·max Σ U E − (2750+7s)² ≥ 0**. For example, at s = 63 the maximum
Σ U E = 252, so V = 8,818,319. `stage2/cert_o{o}_s{s}.json` holds, for each s, the exact optimal weighting (the
witness) and the exact duals.

Files: `stage2_summary.csv` (exact max Σ U E, threshold, exact V per opening and s) and `stage2_certs.tar.gz`
(120 certificate files). Smallest V = 8,818,319 at s = 63, on both openings. The smallest ratio
max Σ U E / threshold is 1.866.

`verify2.py` is independent too. For each witness it checks closedness of every weighted box, w ≥ 0, Σw = 12, every
row floor and cell floor, and Σ E = s, all exactly. It then evaluates V exactly from the U table.

Why the margin is so wide: with U ≥ 3 everywhere for s ≤ 106, Σ U E ≥ 3s, far above the threshold
(2750+7s)²/75400 ≈ 135 at s = 63. For s ≥ 107, U ≥ 2 gives Σ U E ≥ 2s ≥ 214 against a threshold of at most 172.3.
So any feasible weighting is already a witness, and the exact optima above only confirm it.

## Reproduce
```
pip install highspy python-flint numpy scipy
python base.py                 # model.npz + orbits.json (closed sets, boxes, cells, stabiliser orbits)
python lp.py 0 0 154 o0.jsonl  # opening 0, all representatives (parallelise by splitting the range)
python lp.py 1 0 298 o1.jsonl
python repair.py 0 <dir> rep0.jsonl ; python repair.py 1 <dir> rep1.jsonl
python verify.py o0_table.jsonl.gz [step]
python lp2.py 0 table stage2_o0.jsonl ; python lp2.py 1 table stage2_o1.jsonl   # needs the merged table/ dir
mkdir stage2; tar xzf stage2_certs.tar.gz -C stage2; python verify2.py          # checks all 120 witnesses
```
Compute: about 45 minutes on 18 cores for the full table, plus about one hour per opening for stage 2 with explicit
certificates.

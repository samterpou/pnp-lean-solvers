# og-9b47f7e69cdc: audit of the q = 18 branch of og-791ce6a5d2c7

Hypotheses, taken literally from the statement:
- q = 18; `shape 18 X Y Z`;
- 11, 19 ∉ X ∪ Y;
- 17 ∈ X ∪ Y or 20 ∈ X ∪ Y.

## Triples and classes (`python triples.py`, under 1 s)
- **326 ordered triples** (X,Y,Z) meet the hypotheses (163 up to X↔Y). They are listed in `triples.json`.
- Row symmetries: the AG(2,5) collineations that preserve the table, A = {0,1,5,6,13,23}, row 0 and row 18. Only **2** exist: the identity and one involution.
- Quotient by X↔Y and that involution: **82 classes**. 81 have 4 ordered members and 1 has 2.
- Case of each class (`classes.csv`): 59 classes contain 20 but not 17; 23 contain both 17 and 20. No class has 17 without 20.

## Per-class pay LP optimum (`run_classes.py`, exact)
The LP is pay/65535: max Σ_gap w + 3 Σ_{A∖(X∪Y∪Z)} r, subject to (f s).sum w + s.sum r ≤ 1 for all s. Only closed row sets matter.
- Solved by HiGHS row generation, then the final basis solved in rationals (python-flint).
- Checked exactly: primal feasibility on all closed sets, y ≥ 0, dual feasibility on every variable, and primal value = dual value.
- **Optimum range over the 82 classes: 10.2382 … 10.2995** (exact rationals in `classes.csv` and `classes_exact.json.gz`, with x and y).
- Flooring 65535·x gives an integer table that pays its class (int pay > 655350) for every class.

## Menu of integer tables (`peel.py`, `finalize.py`)
- **41 integer tables pay all 326 ordered triples.**
- Pay is symmetric in X and Y. Every table satisfies (f s).sum w + s.sum r ≤ 65535 for every row set s; the maximum load is ≤ 65524.
- Assigned pays are ≥ 655485 > 655350.
- Files: `menu.json` holds the tables over the cells listed in it, plus r_0..r_24. `assignment.csv` gives the table for each ordered triple.
- How the tables were found: tables were peeled per {X,Y} group (5 groups of 23, 23, 36, 36 and 45 unordered triples, giving 8, 8, 8, 8 and 9 tables).
  An exact set cover over the 41 tables confirms that no proper subset of them suffices.
- **Lower bound: 2.** The 8 triples in `maxmin_g0_8.json` have LP max-min 9.8707 < 10, so no single table pays all of them. This is a floating-point LP value with a 0.13 margin.
- Pairwise, every pair tested fits a shared table: the LP max-min within one {X,Y} group is about 10.15–10.19, and across groups it is about 10.04–10.06.
  So pair conflicts give nothing better. The least number of tables is between 2 and 41.

## Independent check: `python verify_menu.py menu.json` (about 90 s)
The checker works from the statement's definitions only. It:
1. re-enumerates the triples and checks they equal the listed 326;
2. checks every table against every closed row set, plus s = all rows (Σr ≤ 65535), in integer arithmetic;
3. recomputes each assigned pay.

All checks pass.

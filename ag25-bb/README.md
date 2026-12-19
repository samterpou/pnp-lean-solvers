# ag25-bb: certified LP engine for the AG(2,5) cover rows

A self-serve toolkit for the og AG25 family of rows: og-85b968d2a794, og-ecc01bdbf17b, og-940f9b6dfc8f and their cut pieces. You describe a sub-case in a small JSON spec. The engine either refutes it with integer certificates, or tells you which branches stay hard. Certificates are checked by `check.py`, which shares no code with the engine. Needs numpy, scipy and highspy (`pip install numpy scipy highspy`).

## The bound
A spec lists fixed boxes, the zero cells that must be covered, row and column degree needs (default 3), and the slots still to choose. Each slot ranges over closed boxes filtered by `contains` [i,j], `shape` [r,c], `rows_in` and `cols_in`, with a multiplicity `mult`. For any integer weights Y ≥ 0 on the uncovered required cells and on the row and column needs:

    need·Y ≤ Σ over slots of mult × max over the slot's family of s(B),    s(B) = Y(required cells in B) + Y(rows of B) + Y(cols of B)

If need·Y exceeds the right-hand side, the sub-case has no solution. Y comes from a dual LP (row generation over all 360,905 closed boxes), floored at scale 10^6 and checked in integers.

## Usage
    python engine.py lp examples/c841.json          # pooled bound (prints 1.091138: no certificate)
    python engine.py cover1 examples/ecc_key4.json 0  # branch on slot 0: 26 candidates, 26 certificates, all refuted (~3 min)
    python check.py examples/ecc_key4.json examples/ecc_key4_cover1.jsonl   # independent check

- `lp`: one certificate if the pooled bound is below 1.
- `cover1 SPEC t`: branches on slot t (mult 1). Each certificate refutes every candidate B with s(B) < thr, so usually a few certificates clear thousands of candidates. Candidates that no certificate reaches are printed as **hard**. To go deeper, fix one into `fixed` and rerun.

## Rules of thumb (from og-940f9b6dfc8f, og-da9d986af562, og-c841bc0b6125)
- **Pooled bounds** around 1.0–1.1 usually need one or two levels of branching. Single-slot cases often land around 0.96–0.98, and a third fixed box around 0.93.
- **Branching on one slot works best** when its family is small (shape plus a contained cell) or the other slots are tightly constrained.
- **Symmetry won't save you:** the anchor's stabilizer has 12 elements, and with the designated positions it is trivial (see `ag25-sym`).
- **`og take` the row before a long run.**

## pairs/ (experimental, og-c841bc0b6125)
Two-level branching over a pair of slots:
- `pairs2.py` keeps a packed coverage map over |F0|×|F1| pairs and refutes threshold regions s(B0)+s(B1) < thr.
- `hard3.py` sweeps a third slot for pairs whose two-level bound is ≥ 1.
- `check_pairs.py` is the independent checker for the pair certificates.

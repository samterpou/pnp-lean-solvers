# Symmetries of the AG(2,5) table (the 25 × 30 table of the og AG25 rows)

`python autos.py` builds all **12,000** automorphisms (row permutation, column permutation) of the table. These are the collineations of AG(2,5), i.e. AGL(2,5). The script maps one affine frame onto every ordered non-collinear triple, closes under joins, meets and parallels, and keeps only the maps that preserve all 750 cells. It runs in about 15 s and writes `group.json`.

`orbits.py` acts on cells, row sets and boxes, and computes stabilizers and orbit representatives.

## Facts useful for case splits
- **Stabilizer of the anchor** a = ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28}): **12 elements.** The 1000 closed 6x9 boxes form a single orbit, so 12000/1000 = 12. Anchor-only rows can therefore drop at most a factor of 12 by symmetry.
- **Anchor plus the six designated positions** s = (2,18),(11,7),(12,12),(14,24),(17,27),(20,9), fixed pointwise or setwise: **trivial.** Adding a second box such as box{5,13,17,19} also leaves only the identity. Rows that carry the designated positions gain nothing from symmetry.
- **The 360,905 closed boxes fall into 79 orbits** (`box_orbits.json` lists shape, orbit size and a representative index in row-mask order). Some notes:
  - 6x9 is one orbit (1000).
  - 5x10 splits into 6000 + 600; 10x5 is one orbit (600).
  - 7x7 splits into 6000 + 6000.
  - 3x15 is one orbit (2000).
  - 4x12 splits into 1500 + 3000 + 2000.

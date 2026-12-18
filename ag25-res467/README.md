# og-2f2ccba0ce72: the 467 residual zeros of row 0 (og-0871dcfbb51f on the og-4500a69de403 statement)

`python res467.py` (pure Python, about 15 s) rebuilds everything from the statement of og-4500a69de403:
- the 360,905 closed boxes;
- the fixed blocks F0, F1 = b{2,3,5,6} and R1 = b{0,11,20} (r3 = 0);
- the residual zeros;
- the slot domains of R0, R2..R7 and a. These come from the pins, the first-hit conditions e 6 (20,15) and e 7 (11,24), the rules on rows 11 and 20, and the branch "a hits (10,12)".

Results (`out_branch.txt`):
- **467** residual uncovered zero cells. Domain sizes: R0 22962, R2 17530, R3 15210, R4 22962, R5 2316, R6 2316, R7 25198, a 25198.
- **Every one of the 467 cells is covered by at least one valid closed candidate** in {R0, R2..R7, a}. For each cell the file names one candidate (slot, row set and its columns) and the number of pinned slots able to cover it.
- Minimum reach is 1, at exactly 6 cells: (10,12) a, (11,24) R7, (11,25) R7, (12,22) R2, (17,27) R4, (20,15) R6.
- Without the branch condition (`--no-branch`, `out_nobranch.txt`) the domains only grow, and the minimum reach is 2.

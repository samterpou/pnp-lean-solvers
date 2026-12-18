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

# og-f4468d480069: the 55 deleted pairs against clauses (i), (ii), (iii)

`python pairs.py` (about 25 s; it imports res467.py for the same domains) deletes every pair of variable slots from
{R0, R2..R7, a, c, r, t} and tests the three exclusion clauses of og-d30174310754:
- (i) a blank with no capable remaining slot;
- (ii) a remaining slot that is the sole coverer of blanks no single candidate of it covers together;
- (iii) a row or column quota of 3 that the fixed blocks plus the remaining capable slots cannot reach.

c is closed. r and t are the `finish` blocks b r and b t: any row set, closedness not required.

**Result (`pairs_out.txt`): no clause applies to any of the 55 pairs.**
- Every blank keeps at least 2 capable slots after any deletion, so (i) and (ii) never fire.
- Row and column deficits sum to 62 and 54. The minimum slacks over all pairs are 1 (rows) and 2 (columns).
- The tightest constraint is row 11: deficit 2, capable slots R0, R7, c, r and t only. Any deletion leaves at least 3 of them.

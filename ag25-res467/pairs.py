"""og-f4468d480069: row 0 of og-0871dcfbb51f. Delete every pair of variable slots from {R0,R2..R7,a,c,r,t} (55 pairs)
and test the three exclusion clauses of og-d30174310754 ("remove a pair if the remaining slots cannot cover a blank
or quota, or if a slot cannot cover its uniquely assigned blanks together"):
  (i)   some residual blank has no capable slot among the remaining ones;
  (ii)  some remaining slot m is the only capable slot of a set U_m of blanks, and no single candidate of m covers all
        of U_m at once;
  (iii) some row (column) cannot reach its quota 3: fixed blocks containing it + remaining slots able to contain it < 3.
Domains as in res467.py (statement of og-4500a69de403, r3 = 0, branch a hits (10,12)). c must be closed (it is in L).
r and t are the finishing blocks b r, b t of `finish`: any row set, closedness not required (an empty row set gives
all columns and covers nothing), so they can cover any blank and contain any row or column.
Usage: python pairs.py [--no-branch]
"""
import sys, itertools
sys.argv = sys.argv[:1] + [a for a in sys.argv[1:]]
import res467 as R   # rebuilds the closed boxes, fixed blocks, residual cells and pinned domains (prints its listing)

CELLS = R.RES
fixed_rows = [R.F0[0], R.F1r, R.R1r]
fixed_cols = [R.F0[1], R.COLS[R.F1r], R.COLS[R.R1r]]
def rowdef(i): return max(0, 3 - sum((r >> i) & 1 for r in fixed_rows))
def coldef(j): return max(0, 3 - sum(j in c for c in fixed_cols))

DOM = dict(R.DOM); DOM['c'] = R.CLOSED
VAR = [0, 2, 3, 4, 5, 6, 7, 'a', 'c', 'r', 't']
name = lambda k: R.name(k) if k not in ('c', 'r', 't') else k
FREE = ('r', 't')
cap_cell = {k: ({x for x in CELLS} if k in FREE else {x for x in CELLS if any(R.has(r, x) for r in DOM[k])}) for k in VAR}
cap_row = {k: (set(range(25)) if k in FREE else {i for i in range(25) if any((r >> i) & 1 for r in DOM[k])}) for k in VAR}
cap_col = {k: (set(range(30)) if k in FREE else {j for j in range(30) if any(j in R.COLS[r] for r in DOM[k])}) for k in VAR}

first = None
for p, q in itertools.combinations(VAR, 2):
    rem = [k for k in VAR if k not in (p, q)]
    bad = None
    # (i)
    for x in CELLS:
        if not any(x in cap_cell[k] for k in rem): bad = ('i', 'blank %s has no capable slot' % (x,)); break
    # (ii)
    if not bad:
        for m in rem:
            U = [x for x in CELLS if x in cap_cell[m] and not any(x in cap_cell[k] for k in rem if k != m)]
            if U and m not in FREE and not any(all(R.has(r, x) for x in U) for r in DOM[m]):
                bad = ('ii', 'slot %s is sole coverer of %s and no candidate covers them together' % (name(m), U)); break
    # (iii)
    if not bad:
        for i in range(25):
            if sum(i in cap_row[k] for k in rem) < rowdef(i): bad = ('iii', 'row %d quota' % i); break
    if not bad:
        for j in range(30):
            if sum(j in cap_col[k] for k in rem) < coldef(j): bad = ('iii', 'column %d quota' % j); break
    rslack = min(sum(i in cap_row[k] for k in rem) - rowdef(i) for i in range(25))
    cslack = min(sum(j in cap_col[k] for k in rem) - coldef(j) for j in range(30))
    reach = min(sum(x in cap_cell[k] for k in rem) for x in CELLS)
    print('delete {%s,%s}: %s | min capable slots per blank %d, min row slack %d, min column slack %d' % (
        name(p), name(q), ('FORBIDDEN by (%s): %s' % bad) if bad else 'no clause applies', reach, rslack, cslack))
    if bad and first is None: first = (p, q, bad)
print('row deficits (sum):', sum(rowdef(i) for i in range(25)), ' column deficits (sum):', sum(coldef(j) for j in range(30)))
print('RESULT:', 'none of (i),(ii),(iii) applies to any of the 55 pairs' if first is None else
      'first failing pair {%s,%s}, clause (%s): %s' % (name(first[0]), name(first[1]), first[2][0], first[2][1]))

"""og-2f2ccba0ce72: row 0 of og-0871dcfbb51f on the og-4500a69de403 statement (third row r3 = 0, so R1 = {0,11,20}).

Builds everything from the statement of og-4500a69de403:
  z i j  <=>  bit j of M[i] is 0;  b(r) = (r, {j : all i in r have z i j});  h r (i,j) <=> i in r and j in b(r).2.
  Every block in L must be closed: r nonempty, b(r).2 nonempty, and every row allowing all of b(r).2 lies in r.
Fixed blocks: F0 = ({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28}), F1 = b{2,3,5,6}, R1 = b{0,11,20}.
Residual cells: zeros of the table covered by none of F0, F1, R1.
Slot domains (closed row sets r; "contains x" means h r x), from the statement's conjuncts:
  R0 contains (2,18); R2 (12,12); R3 (14,24); R4 (17,27); R5 (20,9) and (8,2); R6 (20,15) and (10,7);
  R7 contains (11,24);  e 6 (20,15): R0..R5 do not contain (20,15);  e 7 (11,24): R0..R6 do not contain (11,24);
  11 in R k only for k in {0,1,7};  20 in R k only for k in {1,4,5,6};
  a-branch x = (10,12) (the "a hits (10,12)" branch used on og-0871dcfbb51f): a contains (10,12) and no R k does.
  (With the branch condition dropped the domains only grow, so the coverage statement below still holds.)
Output: the residual count, the domain sizes, and for each residual cell one covering candidate per the first slot
(in the order R0,R2..R7,a) that has one, plus the number of pinned slots able to cover it.
Usage: python res467.py [--no-branch]
"""
import sys

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
     142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
     538452098, 539017476, 541132296, 545392688]
def z(i, j): return (M[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
def bcols(r): return [j for j in range(30) if r & ZR[j] == r]
def closed(r):
    c = bcols(r)
    if not r or not c: return False
    cl = FULL
    for j in c: cl &= ZR[j]
    return cl == r
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
CLOSED = sorted(r for r in seen if closed(r))
assert len(CLOSED) == 360905
COLS = {r: set(bcols(r)) for r in CLOSED}
def has(r, x): return (r >> x[0]) & 1 and x[1] in COLS[r]
rows = lambda r: [i for i in range(25) if r >> i & 1]
bit = lambda s: sum(1 << i for i in s)

F0 = (bit([0, 1, 5, 6, 13, 23]), {2, 4, 7, 8, 12, 19, 23, 24, 28})
F1r = bit([2, 3, 5, 6]); R1r = bit([0, 11, 20])
assert closed(F1r) and closed(R1r) and has(R1r, (11, 7)) and has(R1r, (20, 11)) and bin(R1r).count('1') == 3
fixed = [F0, (F1r, COLS[F1r]), (R1r, COLS[R1r])]
ZEROS = [(i, j) for i in range(25) for j in range(30) if z(i, j)]
RES = [x for x in ZEROS if not any((r >> x[0]) & 1 and x[1] in c for r, c in fixed)]

branch = '--no-branch' not in sys.argv
X = (10, 12)
def ok(k, r):
    """slot k in 0..7 (k=1 is fixed) or 'a'"""
    if k == 'a':
        return has(r, X) if branch else True
    need = {0: [(2, 18)], 2: [(12, 12)], 3: [(14, 24)], 4: [(17, 27)], 5: [(20, 9), (8, 2)], 6: [(20, 15), (10, 7)],
            7: [(11, 24)]}[k]
    if not all(has(r, x) for x in need): return False
    if k <= 5 and has(r, (20, 15)): return False
    if k <= 6 and has(r, (11, 24)): return False
    if (r >> 11) & 1 and k not in (0, 1, 7): return False
    if (r >> 20) & 1 and k not in (1, 4, 5, 6): return False
    if branch and has(r, X): return False
    return True
SLOTS = [0, 2, 3, 4, 5, 6, 7, 'a']
DOM = {k: [r for r in CLOSED if ok(k, r)] for k in SLOTS}
name = lambda k: 'a' if k == 'a' else 'R%d' % k

print('residual uncovered zero cells:', len(RES))
print('domain sizes:', {name(k): len(v) for k, v in DOM.items()}, '(branch a hits (10,12))' if branch else '(no branch condition)')
reach_min, missed = 99, 0
for x in RES:
    reach, first = 0, None
    for k in SLOTS:
        hit = next((r for r in DOM[k] if has(r, x)), None)
        if hit is not None:
            reach += 1
            if first is None: first = (k, hit)
    if first is None:
        missed += 1; print('cell', x, 'NOT covered by any pinned candidate'); continue
    reach_min = min(reach_min, reach)
    k, r = first
    print('cell (%d,%d): %s rows %s cols %s ; pinned slots able to cover it: %d' % (x[0], x[1], name(k), rows(r),
          sorted(COLS[r]), reach))
print('cells:', len(RES), 'missed:', missed, 'min number of pinned slots covering a cell:', reach_min)

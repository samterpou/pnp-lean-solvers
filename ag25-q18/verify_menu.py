"""Independent check of menu.json for og-9b47f7e69cdc / og-791ce6a5d2c7 (q = 18 branch), from the statement only:
  1. re-enumerate the ordered triples (X,Y,Z) satisfying every hypothesis with q = 18 (shape, 11,19 ∉ X∪Y,
     17 or 20 ∈ X∪Y) and check that the assignment lists exactly these;
  2. for every table (w, r) in the menu: for EVERY row set s, (f s).sum w + s.sum r <= 65535.  Checked over all
     2^25 row sets implicitly: for a fixed column set the left side is largest on the closure, so it suffices to check
     the closed row sets (each nonempty column set's full row set), plus s = all rows (no columns: sum r <= 65535);
     closed row sets are enumerated as intersections of column zero-sets;
  3. for every triple: 655350 < (gap A X Y Z).sum w + 3 * (A \\ (X∪Y∪Z)).sum r with its assigned table.
Integer arithmetic throughout.  Usage: python verify_menu.py menu.json"""
import json, sys, itertools
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
     142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
     538452098, 539017476, 541132296, 545392688]
def z(i, j): return (M[i] >> j) & 1 == 0
def C(S): return frozenset(j for j in range(30) if all(z(i, j) for i in S))
def f(S): return {(i, j) for i in S for j in C(S)}
A = frozenset({0, 1, 5, 6, 13, 23}); q = 18
m = json.load(open(sys.argv[1]))
cells = [tuple(c) for c in m['cells']]; NCELL = len(cells)
tables = {int(k): v for k, v in m['tables'].items()}
# 1. triples
def front(X): return q in X and len(X) == 4 and len(C(X)) == 12 and X & A == {0}
fr = [frozenset(t) for t in itertools.combinations(range(25), 4) if front(frozenset(t))]
Z0 = [j for j in range(30) if z(0, j)]
trip = set()
for X in fr:
    for Y in fr:
        if C(X) | C(Y) != C({0, q}): continue
        XY = X | Y
        if (11 in XY or 19 in XY) or not (17 in XY or 20 in XY): continue
        for t in itertools.combinations(range(25), 5):
            Z = frozenset(t)
            if len(C(Z)) != 10 or Z & (A | XY) != {0}: continue
            if all(j in C(Z) for j in Z0 if j not in C(A) and j not in C(X) and j not in C(Y)):
                trip.add((tuple(sorted(X)), tuple(sorted(Y)), tuple(sorted(Z))))
listed = {(tuple(a['X']), tuple(a['Y']), tuple(a['Z'])) for a in m['assignment']}
print('triples meeting the hypotheses:', len(trip), '; listed:', len(listed), '; equal:', trip == listed)
assert trip == listed
# 2. tables
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
seen = {FULL}; frn = [FULL]
while frn:
    frn = [u for u in {s & t for s in frn for t in ZR} if u not in seen and not seen.add(u)]
CID = {c: k for k, c in enumerate(cells)}
for k, W in tables.items():
    assert len(W) == NCELL + 25 and all(isinstance(v, int) and v >= 0 for v in W)
    w = {c: W[CID[c]] for c in cells}; r = W[NCELL:]
    assert all(c[0] != 0 for c in cells)      # row-0 cells carry weight 0 (not in any gap)
    worst = 0
    for s in seen:
        rows = [i for i in range(25) if s >> i & 1]
        cs = [j for j in range(30) if s & ZR[j] == s]
        tot = sum(w.get((i, j), 0) for i in rows for j in cs) + sum(r[i] for i in rows)
        worst = max(worst, tot)
        assert tot <= 65535, (k, rows)
    print('table', k, 'feasible: max load over all row sets', worst)
# 3. pays
A_f = f(A)
low = None
for a in m['assignment']:
    X, Y, Z = map(frozenset, (a['X'], a['Y'], a['Z'])); W = tables[a['table']]
    cov = A_f | f(X) | f(Y) | f(Z)
    gap = [(i, j) for i in range(1, 25) for j in range(30) if z(i, j) and (i, j) not in cov]
    pay = sum(W[CID[c]] for c in gap) + 3 * sum(W[NCELL + i] for i in A - X - Y - Z)
    assert pay > 655350 and pay == a['int_pay']
    low = pay if low is None else min(low, pay)
print('all', len(m['assignment']), 'ordered triples paid; minimum pay', low, '> 655350 with', len(tables), 'tables')

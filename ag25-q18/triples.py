"""og-9b47f7e69cdc, step 1: the ordered (X,Y,Z) triples of the q=18 branch of og-791ce6a5d2c7, and their classes.

Literal from the statement of og-791ce6a5d2c7:
  front q X : q in X, |X| = 4, |C X| = 12, X ∩ A = {0}            (A = {0,1,5,6,13,23})
  shape q X Y Z : front q X, front q Y, C X ∪ C Y = C {0,q}, |Z| = 5, |C Z| = 10, Z ∩ (A ∪ X ∪ Y) = {0}, fill A X Y Z
  fill E X Y Z : every j with z 0 j, j ∉ C E, j ∉ C X, j ∉ C Y has j ∈ C Z
  q = 18; 11, 19 ∉ X ∪ Y; 17 ∈ X ∪ Y or 20 ∈ X ∪ Y.
Symmetries: X <-> Y, and the row permutations that come from collineations of AG(2,5) (rows = points 5x+y, columns =
lines) preserving the table, A, row 0 and row 18 (hence every hypothesis); computed here exhaustively.
"""
import itertools, json

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
     142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
     538452098, 539017476, 541132296, 545392688]
def z(i, j): return (M[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
def C(S): return frozenset(j for j in range(30) if all(z(i, j) for i in S))
A = frozenset({0, 1, 5, 6, 13, 23}); q = 18
CA, C0q = C(A), C({0, q})
others = [i for i in range(25) if i not in A]
fronts = [frozenset(X) for X in (set(t) | {0, q} for t in itertools.combinations([i for i in others if i != q], 2))
          if len(C(X)) == 12]
fronts = [X for X in fronts if q in X and len(X) == 4 and X & A == {0}]
Z0 = [j for j in range(30) if z(0, j)]
triples = []
for X in fronts:
    for Y in fronts:
        if C(X) | C(Y) != C0q: continue
        XY = X | Y
        if 11 in XY or 19 in XY: continue
        if not (17 in XY or 20 in XY): continue
        need = [j for j in Z0 if j not in CA and j not in C(X) and j not in C(Y)]
        for t in itertools.combinations([i for i in range(25) if i not in (A | XY)], 4):
            Z = frozenset(t) | {0}
            if len(C(Z)) != 10: continue
            if all(j in C(Z) for j in need):
                triples.append((X, Y, Z))
print('ordered triples:', len(triples))

# collineations of AG(2,5): point maps (x,y) -> M(x,y)+v with M invertible over F5; keep those preserving the table
pts = [(i // 5, i % 5) for i in range(25)]
def line_set(j): return frozenset(i for i in range(25) if not z(i, j))   # the points ON column j's line (non-zeros)
LINES = [line_set(j) for j in range(30)]
syms = []
for a, b, c, d in itertools.product(range(5), repeat=4):
    if (a * d - b * c) % 5 == 0: continue
    for e, f in itertools.product(range(5), repeat=2):
        perm = [5 * ((a * x + b * y + e) % 5) + (c * x + d * y + f) % 5 for x, y in pts]
        img = [frozenset(perm[i] for i in L) for L in LINES]
        if set(img) != set(LINES): continue
        if frozenset(perm[i] for i in A) != A or perm[0] != 0 or perm[q] != q: continue
        syms.append(perm)
print('row symmetries fixing table, A, row 0, row 18:', len(syms))
def canon(t):
    X, Y, Z = t
    best = None
    for p in syms:
        mp = lambda S: tuple(sorted(p[i] for i in S))
        for a, b in ((X, Y), (Y, X)):
            k = (mp(a), mp(b), mp(Z))
            if best is None or k < best: best = k
    return best
cls = {}
for t in triples:
    cls.setdefault(canon(t), []).append(t)
reps = sorted(cls)
print('classes:', len(reps))
out = []
for k in reps:
    X, Y, Z = map(frozenset, k)
    case = '17' if 17 in X | Y else '20'
    if 17 in X | Y and 20 in X | Y: case = '17+20'
    out.append({'X': sorted(X), 'Y': sorted(Y), 'Z': sorted(Z), 'case': case, 'size': len(cls[k]),
                'members': [[sorted(a), sorted(b), sorted(c)] for a, b, c in cls[k]]})
json.dump({'triples': [[sorted(a), sorted(b), sorted(c)] for a, b, c in triples], 'classes': out,
           'syms': syms}, open('triples.json', 'w'))
from collections import Counter
print('class sizes:', Counter(o['size'] for o in out), 'cases:', Counter(o['case'] for o in out))

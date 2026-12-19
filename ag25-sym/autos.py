"""Automorphism group of the AG(2,5) non-incidence table used by the og AG25 rows.
Rows = 25 points, columns = 30 lines, zero <=> point not on line (bit j of M[i] is 1 <=> point i on line j).
An automorphism is a pair (row permutation P, column permutation Q) with M[P i] bit Q j == M[i] bit j.
These are the collineations of AG(2,5): |AGL(2,5)| = 25 * 480 = 12000.
Construction: map a fixed frame (3 non-collinear points) to every ordered non-collinear triple, extend by
join / meet / parallel closure, keep the maps that preserve every incidence. Writes group.json."""
import json, itertools, sys
M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
on = [[(M[i] >> j) & 1 == 1 for j in range(30)] for i in range(25)]
LP = [frozenset(i for i in range(25) if on[i][j]) for j in range(30)]          # points of each line
assert all(len(L) == 5 for L in LP)
line_of = {}
for j, L in enumerate(LP):
    for a, b in itertools.combinations(sorted(L), 2): line_of[(a, b)] = line_of[(b, a)] = j
def join(a, b): return line_of[(a, b)]
def meet(j, k):
    s = LP[j] & LP[k]; return next(iter(s)) if s else None
def parallel(j, a):   # line through point a disjoint from line j
    for k in range(30):
        if a in LP[k] and (k == j or not (LP[k] & LP[j])): return k
frame = (0, 1, None)
frame = (0, 1, next(c for c in range(2, 25) if line_of[(0, 1)] != line_of[(0, c)]))
def extend(img):
    """img: dict point->point for frame; close under join/meet/parallel; return (P, Q) or None"""
    P = dict(img); Q = {}
    changed = True
    while changed:
        changed = False
        pts = list(P)
        for a, b in itertools.combinations(pts, 2):
            j = join(a, b)
            if j not in Q:
                if P[a] == P[b]: return None
                Q[j] = join(P[a], P[b]); changed = True
        for j in list(Q):
            for a in list(P):
                if a not in LP[j]:
                    k = parallel(j, a)
                    if k not in Q:
                        k2 = parallel(Q[j], P[a]); Q[k] = k2; changed = True
        ls = list(Q)
        for j, k in itertools.combinations(ls, 2):
            x = meet(j, k)
            if x is not None and x not in P:
                y = meet(Q[j], Q[k])
                if y is None: return None
                P[x] = y; changed = True
    if len(P) < 25 or len(Q) < 30: return None
    Pl = [P[i] for i in range(25)]; Ql = [Q[j] for j in range(30)]
    if sorted(Pl) != list(range(25)) or sorted(Ql) != list(range(30)): return None
    if any(on[Pl[i]][Ql[j]] != on[i][j] for i in range(25) for j in range(30)): return None
    return Pl, Ql
G = []
for a in range(25):
    for b in range(25):
        if b == a: continue
        for c in range(25):
            if c in (a, b) or line_of[(a, b)] == line_of[(a, c)]: continue
            r = extend({frame[0]: a, frame[1]: b, frame[2]: c})
            if r: G.append(r)
print('automorphisms', len(G))
assert len(set(map(lambda g: tuple(g[0]), G))) == len(G)
json.dump(G, open('group.json', 'w'))

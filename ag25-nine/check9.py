"""Independent checker for the og-e5a81bdc4ec2 certificates (shares no code with base9/lp9/cover9).
Why a certificate excludes its pairs. Take a plan V for og-940f9b6dfc8f with n = 20 and |V| = 9: V holds X0 and one
partner P3 (the only boxes containing row 3), Y0 and one partner P20 (the only boxes with row 20), and five neutral
boxes (neither 3 nor 20; no box has both). Each colour class of E = H minus the V-cover has all its row-column pairs free
(ok), so it lies in rows(class) x cols(class), a free rectangle inside the closed box (rows free on those columns,
their common columns); so H is covered by the 9 boxes plus 3 closed boxes. For weights W >= 0 on H:
W(H) <= W(X0) + W(Y0) + W(P3) + W(P20) + sum of 5 neutral + sum of 3 closed  <=  W(X0)+W(Y0)+max_P3+max_P20+5 max_N+3 max_all.
P3 ranges over closed boxes with 3, without 20, |cols ∩ J3| <= 4 and J3 ⊆ cols X0 ∪ cols P3; P20 likewise for J20, <= 3.
So W(H) > right side excludes every plan with this (X0, Y0). Usage: python check9.py certs_*.jsonl"""
import sys, json, glob, itertools
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
     142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
     538452098, 539017476, 541132296, 545392688]
fr = lambda i, j: not (M[i] >> j) & 1
colsof = lambda S: frozenset(j for j in range(30) if all(fr(i, j) for i in S))
rowsof = lambda C: frozenset(i for i in range(25) if all(fr(i, j) for j in C))
# closed boxes, enumerated dually: closed column sets are the intersections of row free-column sets
rowC = [frozenset(j for j in range(30) if fr(i, j)) for i in range(25)]
Cs = {frozenset(range(30))}; frontier = list(Cs)
while frontier:
    nxt = []
    for C in frontier:
        for rc in rowC:
            D = C & rc
            if D not in Cs: Cs.add(D); nxt.append(D)
    frontier = nxt
closed = [(rowsof(C), C) for C in Cs if C and rowsof(C)]
print('closed boxes', len(closed))
A = [0, 1, 5, 6, 13, 23]; T = [3, 20]
def f(S): C = colsof(S); return {(i, j) for i in S for j in C}
cov = f(A) | f(T)
H = [(i, j) for i in range(25) for j in range(30) if fr(i, j) and (i, j) not in cov]
assert len(H) == 508
J3 = {0, 6, 12, 24, 29}; J20 = {3, 8, 13, 23, 25}
cellsH = [frozenset(k for k, (i, j) in enumerate(H) if i in R and j in C) for R, C in closed]
X = [b for b, (R, C) in enumerate(closed) if 3 in R and 20 not in R and len(C & J3) == 4 and len(cellsH[b]) == 20]
Y = [b for b, (R, C) in enumerate(closed) if 20 in R and 3 not in R and len(C & J20) == 3]
NEU = [b for b, (R, C) in enumerate(closed) if 3 not in R and 20 not in R]
assert len(X) == 7 and len(Y) == 9390, (len(X), len(Y))
key = lambda R, C: (tuple(sorted(R)), tuple(sorted(C)))
# map certificate box ids (row-mask ints of the generator) to boxes: cover9 uses BOX index; it records x0 and covers as
# indices into the generator's BOX list (sorted closed row masks). Rebuild that indexing here independently.
gen_order = sorted(sum(1 << i for i in R) for R, C in closed)
by_mask = {sum(1 << i for i in R): b for b, (R, C) in enumerate(closed)}
gidx = lambda g: by_mask[gen_order[g]]
import numpy as np, scipy.sparse as sp
rr, cc = [], []
for b, ks in enumerate(cellsH):
    for k in ks: rr.append(b); cc.append(k)
KH = sp.csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(len(closed), 508))
isP3 = lambda miss: np.array([3 in R and 20 not in R and len(C & J3) <= 4 and miss <= C for R, C in closed])
isP20 = lambda miss: np.array([20 in R and 3 not in R and len(C & J20) <= 3 and miss <= C for R, C in closed])
NEUm = np.array([3 not in R and 20 not in R for R, C in closed])
cacheP = {}
need = {(x, y) for x in X for y in Y}
done = set(); ncert = 0
files = sorted(set(sum((glob.glob(a) for a in sys.argv[1:]), [])))
for fn in files:
    for line in open(fn):
        c = json.loads(line)
        if 'FAIL' in c: print('certificate file reports an uncovered pair', c); continue
        W = [max(0, v) for v in c['W']]; assert len(W) == 508 and all(isinstance(v, int) for v in W)  # certificate = clipped weights (W >= 0)
        x0 = gidx(c['x0']); R0, C0 = closed[x0]; assert x0 in X
        Wv = np.array(W, dtype=np.int64); sc = KH @ Wv
        wb = lambda b: int(sc[b])
        miss3 = frozenset(J3 - C0); pat = frozenset(c['pattern']); miss20 = frozenset(J20 - pat)
        if ('3', miss3) not in cacheP: cacheP[('3', miss3)] = isP3(miss3)
        if ('20', miss20) not in cacheP: cacheP[('20', miss20)] = isP20(miss20)
        p3 = int(sc[cacheP[('3', miss3)]].max()); p20 = int(sc[cacheP[('20', miss20)]].max())
        mn = int(sc[NEUm].max()); ma = int(sc.max())
        base = wb(x0) + p3 + p20 + 5 * mn + 3 * ma
        tot = sum(W)
        for g in c['covers']:
            y = gidx(g); R, C = closed[y]
            assert y in Y and (C & J20) == pat, 'pattern'
            assert tot > base + wb(y), ('not excluded', c['xi'], g)
            done.add((x0, y))
        ncert += 1
print('certificates', ncert, 'pairs excluded', len(done), 'of', len(need))
print('ALL FIRST PAIRS EXCLUDED' if done >= need else 'INCOMPLETE')

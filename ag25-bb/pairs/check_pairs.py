"""Independent checker for the og-c841bc0b6125 pair-cover certificates (shares no code with pairs.py / lpe.py).
Claim: no ten closed zero boxes exist such that, together with a, b = box{5,8,13,20}, R0 = box{2,5,8,13} and
T = box{2,5,16}, five of them (one each) hold the marks (11,7),(12,12),(14,24),(17,27),(20,9), every row and column
lies in >= 3 of the 14 boxes, and every zero in rows 2,5,16 or in T's columns is covered.
For any such choice and any integer Y >= 0 on the uncovered required cells / row needs / column needs:
  need.Y <= sum over the ten boxes of s(B) <= s(B0) + s(B1) + max_{mark 2} s + max_{mark 3} s + max_{mark 4} s + 5 max s,
s(B) = Y(required uncovered cells in B) + Y(rows of B) + Y(cols of B). So a certificate refutes every (B0, B1) with
s(B0) + s(B1) < thr := need.Y - (the four maxima terms). The union of the refuted regions must be all pairs.
Usage: python check_pairs.py certs.jsonl [every]   (every=k checks only every k-th certificate's arithmetic: sampling)"""
import sys, json, numpy as np, scipy.sparse as sp
M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
fr = lambda i, j: not (M[i] >> j) & 1
rowC = [frozenset(j for j in range(30) if fr(i, j)) for i in range(25)]
Cs = {frozenset(range(30))}; frontier = list(Cs)
while frontier:
    nxt = []
    for C in frontier:
        for rc in rowC:
            D = C & rc
            if D not in Cs: Cs.add(D); nxt.append(D)
    frontier = nxt
rowsof = lambda C: frozenset(i for i in range(25) if all(fr(i, j) for j in C))
colsof = lambda S: frozenset(j for j in range(30) if all(fr(i, j) for i in S))
closed = sorted([(rowsof(C), C) for C in Cs if C and rowsof(C)], key=lambda bx: sum(1 << i for i in bx[0]))
print('closed boxes', len(closed))
bx = lambda S: (rowsof(colsof(S)), colsof(S))
A = (frozenset([0,1,5,6,13,23]), colsof([0,1,5,6,13,23])); B = bx([5,8,13,20]); R0 = bx([2,5,8,13]); T = bx([2,5,16])
assert T[0] == frozenset([2,5,16]) and sum(1 << i for i in B[0]) == 1057056
fixed = [A, B, R0, T]
inb = lambda b, c: c[0] in b[0] and c[1] in b[1]
cells = [(i, j) for i in range(25) for j in range(30) if fr(i, j) and (i in (2,5,16) or j in T[1]) and not any(inb(F, (i, j)) for F in fixed)]
cid = {c: t for t, c in enumerate(cells)}; nC = len(cells)
need = np.array([1] * nC + [max(0, 3 - sum(i in F[0] for F in fixed)) for i in range(25)] + [max(0, 3 - sum(j in F[1] for F in fixed)) for j in range(30)], dtype=np.int64)
rr, cc = [], []
for k, (rs, cs) in enumerate(closed):
    for i in rs:
        for j in cs:
            t = cid.get((i, j))
            if t is not None: rr.append(k); cc.append(t)
        rr.append(k); cc.append(nC + i)
    for j in cs: rr.append(k); cc.append(nC + 25 + j)
K = sp.csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(len(closed), nC + 55))
MARKS = [(11,7),(12,12),(14,24),(17,27),(20,9)]
MB = [np.array([k for k, b in enumerate(closed) if inb(b, c)]) for c in MARKS]
n0, n1 = len(MB[0]), len(MB[1])
cov = np.zeros((n0, (n1 + 7) // 8), np.uint8); n = 0
for line in open(sys.argv[1]):
    c = json.loads(line); Y = np.array(c['Y'], dtype=np.int64)
    assert len(Y) == nC + 55 and (Y >= 0).all()
    sc = K @ Y
    thr = int((need * Y).sum()) - sum(int(sc[MB[t]].max()) for t in (2, 3, 4)) - 5 * int(sc.max())
    s0 = sc[MB[0]]; s1 = sc[MB[1]]
    for r in range(0, n0, 2000):
        cov[r:r + 2000] |= np.packbits(s1[None, :] < (thr - s0[r:r + 2000])[:, None], axis=1)
    n += 1
left = n0 * n1 - int(sum(int(np.unpackbits(cov[r:r + 2000], axis=1)[:, :n1].sum()) for r in range(0, n0, 2000)))
print('certificates', n, 'pairs', n0 * n1, 'not refuted', left)
print('ALL PAIRS REFUTED: NO SOLUTION' if left == 0 else 'INCOMPLETE')

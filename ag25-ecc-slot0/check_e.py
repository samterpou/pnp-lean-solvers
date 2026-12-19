"""Independent checker for og-da9d986af562 (shares no code with lpe.py/certe.py).
Claim: for each of the 26 slot-zero candidates of shape 6x9 (closed, rows 0 and 11, column 7) and each of the 38 keys
25x+y, no R : Fin 11 -> Finset (Fin 25) satisfies the statement of og-ecc01bdbf17b with box (R 0) equal to that candidate.
Argument: in any such R, every box of L is closed; box(R t) for t = 1..4 contains the pins (12,12),(14,24),(17,27),(20,9);
some slot t != 4 holds (5,22) (R0 does only if the candidate does); all zeros are covered; row and column counts >= 3.
For integer weights Y >= 0 on residual cells / rows / columns / witness, summing the cover, quota and witness facts gives
  need . Y  <=  sum over the 10 slots R1..R10 of score(slot)  <=  max over boxes with pin 1 + ... + pin 4 + 6 max over all,
where score(B, slot t) = Y(residual cells of B) + Y(rows of B) + Y(cols of B) + [t != 4 and (5,22) in B] Y_w
(fixed boxes a, b, c, R0 already counted in the needs). need . Y > bound refutes the case.
Usage: python check_e.py 'certs_*.jsonl'"""
import sys, json, glob
import numpy as np, scipy.sparse as sp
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
closed = [(rowsof(C), C) for C in Cs if C and rowsof(C)]
print('closed boxes', len(closed))
order = sorted(range(len(closed)), key=lambda k: sum(1 << i for i in closed[k][0]))   # generator indexes Y by cell/row/col, not boxes
A = (frozenset([0,1,5,6,13,23]), colsof([0,1,5,6,13,23])); B = (frozenset([5,13,17,19]), colsof([5,13,17,19]))
KEYS = [4,8,18,19,29,36,41,44,119,124,183,184,191,209,215,216,219,224,236,249,266,272,274,293,294,298,316,322,394,396,399,418,421,422,472,474,574,599]
CAND = sorted([bx for bx in closed if len(bx[0]) == 6 and len(bx[1]) == 9 and 0 in bx[0] and 11 in bx[0] and 7 in bx[1]],
              key=lambda bx: sum(1 << i for i in bx[0]))
assert len(CAND) == 26
PIN = [(12, 12), (14, 24), (17, 27), (20, 9)]
inb = lambda bx, c: c[0] in bx[0] and c[1] in bx[1]
ZEROS = [(i, j) for i in range(25) for j in range(30) if fr(i, j)]
pinm = [np.array([inb(bx, p) for bx in closed]) for p in PIN]
w522 = np.array([inb(bx, (5, 22)) for bx in closed], dtype=np.int64)
rr, cc = [], []
for k, (rs, cs) in enumerate(closed):
    for i in rs:
        for j in cs: rr.append(k); cc.append(30 * i + j)
G = sp.csc_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(len(closed), 750))
rr, cc = [], []
for k, (rs, cs) in enumerate(closed):
    for i in rs: rr.append(k); cc.append(i)
    for j in cs: rr.append(k); cc.append(25 + j)
RC = sp.csc_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(len(closed), 55))
done = set(); bad = 0
for fn in sorted(set(sum((glob.glob(a) for a in sys.argv[1:]), []))):
    for line in open(fn):
        c = json.loads(line)
        ci, ki = c['ci'], c['ki']; x, y = divmod(KEYS[ki], 25)
        cbox = (rowsof(colsof([2, 5, x, y])), colsof([2, 5, x, y]))
        R0 = CAND[ci]; fixed = [A, B, cbox, R0]
        cells = [cl for cl in ZEROS if not any(inb(F, cl) for F in fixed)]
        cid = {cl: t for t, cl in enumerate(cells)}; nC = len(cells)
        Y = np.array(c['Y'], dtype=np.int64); assert len(Y) == nC + 56 and (Y >= 0).all()
        need = np.array([1] * nC + [max(0, 3 - sum(i in F[0] for F in fixed)) for i in range(25)] +
                        [max(0, 3 - sum(j in F[1] for F in fixed)) for j in range(30)] + [0 if inb(R0, (5, 22)) else 1], dtype=np.int64)
        K = sp.hstack([G[:, [30 * i + j for (i, j) in cells]], RC, sp.csc_matrix((len(closed), 1), dtype=np.int64)]).tocsr()
        base = K @ Y; withw = base + w522 * Y[-1]
        bound = sum(int(withw[pinm[t]].max()) for t in range(3)) + int(base[pinm[3]].max()) + 6 * int(withw.max())
        lhs = int((need * Y).sum())
        if lhs > bound: done.add((ci, ki))
        else: bad += 1; print('NOT refuted', ci, ki, lhs, bound)
print('cases refuted', len(done), 'of', 26 * 38, 'failures', bad)
print('ALL 988 CASES REFUTED' if len(done) == 988 else 'INCOMPLETE')

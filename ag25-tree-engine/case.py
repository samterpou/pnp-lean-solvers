"""Per-case dual LP for og-c841bc0b6125: fix the box X holding mark t0; the remaining 9 boxes are 4 mark boxes + 5 free."""
import sys, json, numpy as np, scipy.sparse as sp, highspy
sys.path.insert(0, '../ecc'); from lpe import BOX, box, z, inb, nb
a = ([0,1,5,6,13,23], [2,4,7,8,12,19,23,24,28]); b = box([5,8,13,20]); R0 = box([2,5,8,13]); T = box([2,5,16])
MARKS = [(11,7),(12,12),(14,24),(17,27),(20,9)]
ALLC = [(i, j) for i in range(25) for j in range(30) if z(i, j) and (i in (2,5,16) or j in T[1])]
G = {}
rr, cc = [], []
for k, (rs, cs) in enumerate(BOX):
    for i in rs:
        for j in cs: rr.append(k); cc.append(30 * i + j)
Gm = sp.csc_matrix((np.ones(len(rr)), (rr, cc)), shape=(nb, 750))
rr, cc = [], []
for k, (rs, cs) in enumerate(BOX):
    for i in rs: rr.append(k); cc.append(i)
    for j in cs: rr.append(k); cc.append(25 + j)
RC = sp.csc_matrix((np.ones(len(rr)), (rr, cc)), shape=(nb, 55))
MB = [np.array([k for k, B in enumerate(BOX) if inb(B, c)]) for c in MARKS]
def lp(fixed, marks_left, nfree):
    cells = [c for c in ALLC if not any(inb(F, c) for F in fixed)]
    nC = len(cells)
    K = sp.hstack([Gm[:, [30 * i + j for i, j in cells]], RC]).tocsr()
    need = np.array([1] * nC + [max(0, 3 - sum(i in F[0] for F in fixed)) for i in range(25)] + [max(0, 3 - sum(j in F[1] for F in fixed)) for j in range(30)], float)
    BLK = [(MB[t], 1) for t in marks_left] + [(np.arange(nb), nfree)]
    nY = K.shape[1]; INF = highspy.kHighsInf
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    for v in range(nY): h.addVar(0, INF)
    for t in range(len(BLK)): h.addVar(-INF, INF)
    cost = np.zeros(nY + len(BLK)); cost[nY:] = [m for _, m in BLK]
    h.changeColsCost(len(cost), np.arange(len(cost), dtype=np.int32), cost)
    nz = np.where(need > 0)[0]; h.addRow(1, 1, len(nz), nz.astype(np.int32), need[nz])
    Yv = need / need.sum(); added = [set() for _ in BLK]; first = True
    while True:
        new = 0; sc = K @ Yv
        for t, (idx, m) in enumerate(BLK):
            s = sc[idx]; uv = -1e18 if first else h.getSolution().col_value[nY + t]
            for o in np.argsort(-s)[:60]:
                if s[o] <= uv + 1e-9: break
                k = int(idx[o])
                if k in added[t]: continue
                added[t].add(k); new += 1; r = K[k]
                h.addRow(-INF, 0, len(r.indices) + 1, np.append(r.indices, nY + t).astype(np.int32), np.append(r.data, -1.0))
        if new == 0: break
        first = False; h.run(); Yv = np.array(h.getSolution().col_value[:nY])
    return h.getInfo().objective_function_value, Yv, K, need, BLK
if __name__ == '__main__':
    t0 = int(sys.argv[1]); import random
    print('mark', MARKS[t0], 'candidates', len(MB[t0]))
    for k in random.Random(1).sample(list(MB[t0]), 8):
        v = lp([a, b, R0, T, BOX[k]], [t for t in range(5) if t != t0], 5)[0]
        print(k, len(BOX[k][0]), len(BOX[k][1]), round(v, 4), flush=True)

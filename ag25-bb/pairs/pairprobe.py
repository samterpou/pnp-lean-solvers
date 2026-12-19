"""Probe: how many (mark-0 box, mark-1 box) pairs does one depth-2 certificate refute?"""
import random, sys, numpy as np, scipy.sparse as sp, highspy
from case import *
def lp_blocks(fixed, BLK):
    cells = [c for c in ALLC if not any(inb(F, c) for F in fixed)]
    nC = len(cells)
    K = sp.hstack([Gm[:, [30 * i + j for i, j in cells]], RC]).tocsr()
    need = np.array([1] * nC + [max(0, 3 - sum(i in F[0] for F in fixed)) for i in range(25)] + [max(0, 3 - sum(j in F[1] for F in fixed)) for j in range(30)], float)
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
    return h.getInfo().objective_function_value, Yv, K, need
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
fixed = [a, b, R0, T]
for _ in range(3):
    k0 = int(rng.choice(MB[0])); k1 = int(rng.choice(MB[1]))
    BLK = [(np.array([k0]), 1), (np.array([k1]), 1), (MB[2], 1), (MB[3], 1), (MB[4], 1), (np.arange(nb), 5)]
    v, Yv, K, need = lp_blocks(fixed, BLK)
    Y = np.maximum(0, np.floor(Yv * 10**6)).astype(np.int64)
    sc = K.astype(np.int64) @ Y
    rest = sum(int(sc[MB[t]].max()) for t in (2, 3, 4)) + 5 * int(sc.max())
    thr = int((need.astype(np.int64) * Y).sum()) - rest      # refuted iff s0 + s1 < thr
    s0 = np.sort(sc[MB[0]]); s1 = np.sort(sc[MB[1]])
    cnt = int(np.searchsorted(s1, thr - s0, side='left').sum())
    print('lp', round(v, 4), 'pairs refuted', cnt, 'of', len(s0) * len(s1), 'frac', round(cnt / (len(s0) * len(s1)), 5), flush=True)

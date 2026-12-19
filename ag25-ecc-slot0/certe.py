"""og-da9d986af562: integer dual certificates, one per (slot-zero candidate ci, key ki).
Weights Y >= 0 on: residual zero cells (need 1 each), rows (need 3 - fixed count), columns (need 3 - fixed count), and the
witness (need 1 unless R0 contains (5,22)). Score of a box B in slot block t = Y(cells of B) + Y(rows of B) + Y(cols of B)
+ [t != slot 4 and (5,22) in B] Y(witness). Any completion has slot sums 1,1,1,1 (R1..R4 with their pins) and 6 (R5..R10),
so  sum_need Y <= sum over the 10 slots of their scores <= max_1 + max_2 + max_3 + max_4 + 6 max_free.
Certificate: sum_need Y > that bound.  Usage: python certe.py WORKER NWORKERS  -> certs_W.jsonl"""
import sys, json, numpy as np, scipy.sparse as sp, highspy
from lpe import BOX, CAND, KEYS, ZEROS, PIN, a, b, box, inb, nb
W, NW = int(sys.argv[1]), int(sys.argv[2])
SCALE = 10 ** 6
ALLROWS = None
pinmask = [np.array([inb(B, p) for B in BOX]) for p in PIN]
has522 = np.array([inb(B, (5, 22)) for B in BOX])
def instance(ci, ki):
    x, y = divmod(KEYS[ki], 25); c = box([2, 5, x, y]); R0 = CAND[ci]
    fixed = [a, b, c, R0]
    cells = [cl for cl in ZEROS if not any(inb(F, cl) for F in fixed)]
    cid = {cl: t for t, cl in enumerate(cells)}
    nC = len(cells); nY = nC + 55 + 1
    I, J = [], []
    for k, (rs, cs) in enumerate(BOX):
        for i in rs:
            for j in cs:
                if (i, j) in cid: I.append(k); J.append(cid[(i, j)])
            I.append(k); J.append(nC + i)
        for j in cs: I.append(k); J.append(nC + 25 + j)
    K = sp.csr_matrix((np.ones(len(I)), (I, J)), shape=(nb, nY))
    need = np.array([1] * nC + [max(0, 3 - sum(i in F[0] for F in fixed)) for i in range(25)] +
                    [max(0, 3 - sum(j in F[1] for F in fixed)) for j in range(30)] + [0 if inb(R0, (5, 22)) else 1], float)
    return K, need, nC
def block_score(K, Yv, t):
    s = K @ Yv
    if t != 3: s = s + has522 * Yv[-1]
    return s
BLK = [(np.where(pinmask[t])[0], 1) for t in range(4)] + [(np.arange(nb), 6)]
def solve(K, need):
    nY = K.shape[1]; INF = highspy.kHighsInf
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    for v in range(nY): h.addVar(0, INF)
    for t in range(5): h.addVar(-INF, INF)
    cost = np.zeros(nY + 5); cost[nY:] = [m for _, m in BLK]
    h.changeColsCost(nY + 5, np.arange(nY + 5, dtype=np.int32), cost)
    nz = np.where(need > 0)[0]
    h.addRow(1, 1, len(nz), nz.astype(np.int32), need[nz])          # sum need*Y = 1, minimise the bound
    Yv = need / need.sum(); added = [set() for _ in range(5)]; first = True
    while True:
        new = 0
        for t, (idx, m) in enumerate(BLK):
            sc = block_score(K, Yv, t)[idx]
            uv = -1e18 if first else h.getSolution().col_value[nY + t]
            for o in np.argsort(-sc)[:60]:
                if sc[o] <= uv + 1e-9: break
                k = int(idx[o])
                if k in added[t]: continue
                added[t].add(k); new += 1
                r = K[k]; ind = list(r.indices); val = list(r.data)
                if t != 3 and has522[k]: ind.append(nY - 1); val.append(1.0)
                ind.append(nY + t); val.append(-1.0)
                h.addRow(-INF, 0, len(ind), np.array(ind, dtype=np.int32), np.array(val))
        if new == 0: break
        first = False
        h.run(); Yv = np.array(h.getSolution().col_value[:nY])
    return h.getInfo().objective_function_value, Yv
if __name__ == '__main__':
    out = open('certs_t%d.jsonl' % W, 'a')
    import glob
    have = set()
    for f in glob.glob('certs_*.jsonl'):
        for l in open(f):
            try: c = json.loads(l); have.add((c['ci'], c['ki']))
            except Exception: pass
    jobs = [(ci, ki) for ci in range(26) for ki in range(38) if (ci, ki) not in have][W::NW]
    done = set()
    try:
        for l in open('certs_t%d.jsonl' % W): c = json.loads(l); done.add((c['ci'], c['ki']))
    except Exception: pass
    for ci, ki in jobs:
        if (ci, ki) in done: continue
        K, need, nC = instance(ci, ki)
        v, Yv = solve(K, need)
        Y = np.maximum(0, np.floor(Yv * SCALE)).astype(np.int64)
        Ki = K.astype(np.int64)
        lhs = int((need.astype(np.int64) * Y).sum())
        bound = sum(m * int(block_score(Ki, Y, t)[idx].max()) for t, (idx, m) in enumerate(BLK))
        ok = lhs > bound
        out.write(json.dumps({'ci': ci, 'ki': ki, 'lp': v, 'ok': ok, 'lhs': lhs, 'bound': bound, 'Y': Y.tolist()}) + '\n'); out.flush()
        print(ci, ki, 'lp bound', round(v, 5), 'cert', ok, flush=True)

import time, numpy as np, random, sys, json
sys.argv = ['x']
import pairs3 as P, pairprobe_lib as C
from covlib import mark
K = C.Kpar.tocsr().astype(np.float64); K.sort_indices(); NEED = C.need_par.astype(np.float64); MB = C.MB; NB = K.shape[0]
Ki = K.astype(np.int64); needI = C.need_par.astype(np.int64)
cov = np.load('cov.npy'); n1 = len(MB[1]); rf = n1 - np.bitwise_count(cov).sum(axis=1).astype(np.int64)
rows = np.where(rf > 0)[0]; base = int(np.bitwise_count(cov).sum())
Ylast = np.array(json.loads(open('lastcert.json').read())['Y'], np.int64); s1last = (Ki @ Ylast)[MB[1]]
nrng = np.random.default_rng(3); rng = random.Random(3)
def unc(r): return np.where(np.unpackbits(cov[r])[:n1] == 0)[0]
def strat(name):
    if name == 'uniform-pair': r = nrng.choice(rows, p=rf[rows] / rf[rows].sum()); U = unc(r); return r, int(rng.choice(list(U)))
    if name == 'rf^2': w = rf[rows].astype(float) ** 2; r = nrng.choice(rows, p=w / w.sum()); U = unc(r); return r, int(rng.choice(list(U)))
    if name == 'top-rows': top = rows[np.argsort(-rf[rows])[:200]]; r = int(rng.choice(list(top))); U = unc(r); return r, int(rng.choice(list(U)))
    if name == 'nearest': r = nrng.choice(rows, p=rf[rows] / rf[rows].sum()); U = unc(r); return r, int(U[np.argmin(s1last[U])])
N = 30
for name in ('uniform-pair', 'rf^2', 'top-rows', 'nearest'):
    gains = []; fails = 0
    for _ in range(N):
        r, c = strat(name); k0, k1 = int(MB[0][r]), int(MB[1][c])
        BLK = [(np.array([k0]), 1), (np.array([k1]), 1), (MB[2], 1), (MB[3], 1), (MB[4], 1), (np.arange(NB), 5)]
        v, Yv = P.lp(K, NEED, BLK)
        if not v < 1: fails += 1; gains.append(0); continue
        c2 = cov.copy(); mark(np.maximum(0, np.floor(Yv * 1e6)).astype(np.int64).tolist(), c2, Ki, needI, MB)
        gains.append(int(np.bitwise_count(c2).sum()) - base)
    print('%-13s fresh pairs/cert mean %6.0f median %6.0f  fails %d' % (name, np.mean(gains), np.median(gains), fails), flush=True)

"""Coverage-aware dual: after the normal LP (value v < 1) for target (k0,k1), re-solve
  min sum_p u_p  s.t. need.Y = 1, t_b >= s(B) (lazy rows, blocks 2..5), t0>=s(k0), t1>=s(k1),
  t0+t1+t2+t3+t4+5 t5 <= 1 - (1-v)/2  (target stays refuted),
  s(B0p)+s(B1p)+t2+t3+t4+5 t5 - u_p <= 1 - delta  for sampled uncovered pairs p, u >= 0.
Compare fresh pairs per certificate (exact integer marking) and time against the plain LP."""
import time, numpy as np, random, sys, highspy
sys.argv = ['x']
import pairs3 as P, pairprobe_lib as C
from covlib import mark
K = C.Kpar.tocsr().astype(np.float64); K.sort_indices(); NEED = C.need_par.astype(np.float64); MB = C.MB; NB = K.shape[0]
Ki = K.astype(np.int64); needI = C.need_par.astype(np.int64)
cov = np.load('cov.npy'); n1 = len(MB[1]); rf = n1 - np.bitwise_count(cov).sum(axis=1).astype(np.int64)
rows = np.where(rf > 0)[0]; base = int(np.bitwise_count(cov).sum()); w = rf[rows].astype(float) ** 2; w /= w.sum()
nrng = np.random.default_rng(21); rng = random.Random(21)
def unc(r): return np.where(np.unpackbits(cov[r])[:n1] == 0)[0]
def sample_pairs(n):
    out = []
    for r in nrng.choice(rows, size=n, p=w):
        U = unc(r); out.append((int(MB[0][r]), int(MB[1][int(rng.choice(list(U)))])))
    return out
def row(k):
    a, b = K.indptr[k], K.indptr[k + 1]; return K.indices[a:b], K.data[a:b]
def cov_lp(k0, k1, v, S, delta=1e-4):
    nY = K.shape[1]; INF = highspy.kHighsInf; nb = 6; nS = len(S)
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1)
    for _ in range(nY): h.addVar(0, INF)
    for _ in range(nb): h.addVar(-INF, INF)
    for _ in range(nS): h.addVar(0, INF)
    cost = np.zeros(nY + nb + nS); cost[nY + nb:] = 1.0
    h.changeColsCost(len(cost), np.arange(len(cost), dtype=np.int32), cost)
    nz = np.where(NEED > 0)[0]; h.addRow(1, 1, len(nz), nz.astype(np.int32), NEED[nz])
    T = [nY + 2, nY + 3, nY + 4, nY + 5]; Tc = [1.0, 1.0, 1.0, 5.0]
    h.addRow(-INF, 1 - (1 - v) / 2, 6, np.array([nY, nY + 1] + T, np.int32), np.array([1.0, 1.0] + Tc))
    for t, k in ((0, k0), (1, k1)):
        i, d = row(k); h.addRow(-INF, 0, len(i) + 1, np.append(i, nY + t).astype(np.int32), np.append(d, -1.0))
    for p, (b0, b1) in enumerate(S):
        i0, d0 = row(b0); i1, d1 = row(b1)
        acc = {}
        for i, d in zip(np.concatenate([i0, i1]), np.concatenate([d0, d1])): acc[int(i)] = acc.get(int(i), 0.0) + float(d)
        idx = list(acc) + T + [nY + nb + p]; val = list(acc.values()) + Tc + [-1.0]
        h.addRow(-INF, 1 - delta, len(idx), np.array(idx, np.int32), np.array(val))
    BLK = [(MB[2], 2), (MB[3], 3), (MB[4], 4), (np.arange(NB), 5)]; added = {t: set() for _, t in BLK}
    Yv = NEED / NEED.sum(); first = True
    while True:
        sc = K @ Yv; new = 0; sol = None if first else h.getSolution().col_value
        for idx, t in BLK:
            s = sc[idx]; uv = -1e18 if first else sol[nY + t]
            part = np.argpartition(-s, 60)[:60] if len(s) > 60 else np.arange(len(s)); order = part[np.argsort(-s[part])]
            for o in order:
                if s[o] <= uv + 1e-9: break
                k = int(idx[o])
                if k in added[t]: continue
                added[t].add(k); new += 1; i, d = row(k)
                h.addRow(-INF, 0, len(i) + 1, np.append(i, nY + t).astype(np.int32), np.append(d, -1.0))
        if new == 0: break
        first = False; h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal: return None
        Yv = np.array(h.getSolution().col_value[:nY])
    return Yv
def fresh(Yv):
    c2 = cov.copy(); Y = np.maximum(0, np.floor(Yv * 1e6)).astype(np.int64).tolist()
    if mark(Y, c2, Ki, needI, MB) is None: return -1
    return int(np.bitwise_count(c2).sum()) - base
targets = sample_pairs(14); A = []; B = []; TA = []; TB = []
for k0, k1 in targets:
    BLK = [(np.array([k0]), 1), (np.array([k1]), 1), (MB[2], 1), (MB[3], 1), (MB[4], 1), (np.arange(NB), 5)]
    t = time.time(); v, Yv = P.lp(K, NEED, BLK); TA.append(time.time() - t)
    if not v < 1: continue
    A.append(fresh(Yv))
    t = time.time(); Y2 = cov_lp(k0, k1, v, sample_pairs(300)); TB.append(time.time() - t)
    B.append(fresh(Y2) if Y2 is not None else -2)
    print('plain %6d  coverage-aware %6d  (%.1fs + %.1fs)' % (A[-1], B[-1], TA[-1], TB[-1]), flush=True)
print('MEAN plain %.0f  aware %.0f  time plain %.2fs aware-extra %.2fs' % (np.mean(A), np.mean([b for b in B if b >= 0]), np.mean(TA), np.mean(TB)))

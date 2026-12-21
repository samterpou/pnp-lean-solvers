"""Fast coverage marking in the ENGINE's coordinates (pairprobe_lib MB order). Same rule as pairs2.mark:
a certificate Y refutes (B0,B1) iff s(B0)+s(B1) < thr, thr = need.Y - max_{MB2} s - max_{MB3} s - max_{MB4} s - 5 max s."""
import numpy as np
from numba import njit
@njit(cache=True)
def _mark(cov, rows, L, o):
    for r in rows:
        for i in range(L[r]):
            c = o[i]; cov[r, c >> 3] |= np.uint8(128 >> (c & 7))
def mark(Y, cov, Ki, need, MB):
    """Returns thr, or None for garbage Y. Ki: int64 CSR (nb x nY)."""
    if not Y or max(Y) > 10 ** 9: return None
    Y = np.asarray(Y, np.int64); sc = Ki @ Y
    thr = int((need * Y).sum()) - sum(int(sc[MB[t]].max()) for t in (2, 3, 4)) - 5 * int(sc.max())
    s0 = sc[MB[0]]; s1 = sc[MB[1]]
    o = np.argsort(s1, kind='stable'); L = np.searchsorted(s1[o], thr - s0, side='left')
    rows = np.nonzero(L)[0]
    if len(rows): _mark(cov, rows, L, o)
    return thr

@njit(cache=True)
def _dominated(Bm):
    """dom[i] = j if box j covers every active coordinate box i covers (j != i; among equal vectors the lowest index survives)."""
    n, w = Bm.shape; dom = -np.ones(n, np.int64)
    for i in range(n):
        for j in range(n):
            if i == j: continue
            ok = True
            for t in range(w):
                if (Bm[i, t] & ~Bm[j, t]) != 0: ok = False; break
            if not ok: continue
            eq = True
            for t in range(w):
                if Bm[i, t] != Bm[j, t]: eq = False; break
            if eq and j > i: continue
            dom[i] = j; break
    return dom
def undominated(K, need, idx):
    """Boolean mask over idx (box ids): True where no other box in idx dominates it on coordinates with need > 0."""
    act = np.where(need > 0)[0]; pos = -np.ones(len(need), np.int64); pos[act] = np.arange(len(act)); W = (len(act) + 63) // 64
    Bm = np.zeros((len(idx), W), np.uint64)
    for r, k in enumerate(idx):
        p = pos[K.indices[K.indptr[k]:K.indptr[k + 1]]]; p = p[p >= 0]
        for q in p: Bm[r, q >> 6] |= np.uint64(1) << np.uint64(q & 63)
    return _dominated(Bm) < 0

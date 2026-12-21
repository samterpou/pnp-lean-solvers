"""Batched, multi-threaded exact marking. Same rule as covlib.mark. Threads own disjoint rows of cov, so there are no write races."""
import numpy as np
from numba import njit, prange
@njit(parallel=True, cache=True, nogil=True)
def scores(data, indices, indptr, YT):
    """int64 K @ YT, YT: nY x q (C order)."""
    n = len(indptr) - 1; q = YT.shape[1]; S = np.zeros((n, q), np.int64)
    for r in prange(n):
        for p in range(indptr[r], indptr[r + 1]):
            d = data[p]; c = indices[p]
            for j in range(q): S[r, j] += d * YT[c, j]
    return S
@njit(parallel=True, cache=True, nogil=True)
def _mark_many(cov, S0, S1, thr):
    q, n0 = S0.shape; n1 = S1.shape[1]; O = np.empty((q, n1), np.int64); V = np.empty((q, n1), np.int64)
    for j in prange(q):
        o = np.argsort(S1[j]); O[j] = o
        for i in range(n1): V[j, i] = S1[j, o[i]]
    for r in prange(n0):
        for j in range(q):
            t = thr[j] - S0[j, r]
            if V[j, 0] >= t: continue
            L = np.searchsorted(V[j], t)
            for i in range(L):
                c = O[j, i]; cov[r, c >> 3] |= np.uint8(128 >> (c & 7))
def mark_many(YI, cov, Ki, need, MB):
    """YI: q x nY nonnegative int64. Marks every pair refuted by any row. Returns the thresholds."""
    YI = np.asarray(YI, np.int64)
    if len(YI) == 0: return np.zeros(0, np.int64)
    if YI.min() < 0 or YI.max() > 10 ** 9: raise ValueError('garbage certificate')
    S = scores(Ki.data, Ki.indices, Ki.indptr, np.ascontiguousarray(YI.T))
    thr = YI @ need - sum(S[MB[t]].max(0) for t in (2, 3, 4)) - 5 * S.max(0)
    _mark_many(cov, np.ascontiguousarray(S[MB[0]].T), np.ascontiguousarray(S[MB[1]].T), thr); return thr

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

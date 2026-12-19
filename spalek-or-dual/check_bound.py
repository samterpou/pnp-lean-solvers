"""Sanity check for SpalekOR.lean: (a) C(n,t)|P(t)| = prod_{s in S-{t}} s/|s-t| for t in S (vs direct product),
(b) sum_t C(n,t)|P(t)| <= 25 for all n in 4..N, and the per-term bounds (t=2: <= 12; t=k^2: <= 4/|k^2-2|)."""
import math, sys
from fractions import Fraction as Fr
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
worst = 0
for n in range(4, N + 1):
    m = math.isqrt(n); S = sorted({k * k for k in range(1, m + 1)} | {2})
    form = {t: math.prod(Fr(s, abs(s - t)) for s in S if s != t) for t in S}
    if n <= 120:                                   # direct check of the identity against P = prod_{i in Z}(1 - t/i)
        Z = [i for i in range(1, n + 1) if i not in S]
        for t in S: assert math.comb(n, t) * abs(math.prod(1 - Fr(t, i) for i in Z)) == form[t], (n, t)
    assert form[2] <= 12
    for k in range(1, m + 1): assert form[k * k] <= Fr(4, abs(k * k - 2)), (n, k)
    tot = 1 + sum(form.values()); worst = max(worst, tot); assert tot <= 25, (n, float(tot))
print('identity checked n<=120; all bounds hold for n = 4..%d; max total = %.6f (<= 25)' % (N, float(worst)))

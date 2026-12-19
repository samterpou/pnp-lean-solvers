"""Independent checker for adeg.py certificate files (shares no code with adeg.py). In exact rationals, for each
certificate (degree d, claimed value eps_d):
 (1) psi on d+2 distinct weights in 0..n has sum |psi| = 1 and sum psi(t) t^j = 0 for j = 0..d
     (so Psi(x) = psi(|x|)/C(n,|x|) on the cube has pure high degree > d);
 (2) |sum psi F| = eps_d: no degree-<=d polynomial approximates F better than eps_d (LOWER bound);
 (3) the given polynomial p (Newton form, degree <= d) has |F(t) - p(t)| <= eps_d on all t in 0..n (UPPER bound).
If the file names a target eps and holds certificates for d-1 and d, it also checks eps_{d-1} > eps >= eps_d,
i.e. the eps-approximate degree is exactly d.   Usage: python -I check_adeg.py cert.json"""
import sys, json
from fractions import Fraction as Fr
D = json.load(open(sys.argv[1])); n, F = D['n'], D['F']
assert len(F) == n + 1 and set(F) <= {1, -1}
vals = {}
for c in D['certs']:
    d, eps = c['d'], Fr(c['eps_d'])
    if 'trivial' in c: assert d >= n and eps == 0; vals[d] = eps; continue
    S = c['support']; psi = [Fr(x) for x in c['psi']]
    assert len(S) == d + 2 and len(set(S)) == d + 2 and all(0 <= t <= n for t in S)
    assert sum(abs(w) for w in psi) == 1
    for j in range(d + 1): assert sum(w * Fr(t) ** j for w, t in zip(psi, S)) == 0, ('orthogonality', j)
    assert abs(sum(w * F[t] for w, t in zip(psi, S))) == eps, 'correlation'
    X = [Fr(x) for x in c['poly_newton_nodes']]; C = [Fr(x) for x in c['poly_newton_coeffs']]; assert len(C) <= d + 1
    def p(t):
        r = C[-1]
        for i in range(len(C) - 2, -1, -1): r = r * (t - X[i]) + C[i]
        return r
    assert max(abs(F[t] - p(Fr(t))) for t in range(n + 1)) <= eps, 'primal error'
    vals[d] = eps
    print('certified: eps_%d(%s, n=%d) = %.12f exactly' % (d, D['func'], n, float(eps)))
if D.get('eps') and len(vals) == 2:
    target = Fr(D['eps']); d0, d1 = sorted(vals)
    assert d1 == d0 + 1 and vals[d0] > target >= vals[d1]
    print('CERTIFIED: %s-approximate degree of %s on %d bits is exactly %d' % (D['eps'], D['func'], n, d1))
else:
    print('CERTIFIED: all values above')

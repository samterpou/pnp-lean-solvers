"""og-5bd51cecac37: exact layer data of Spalek's (2008) dual polynomial for OR_n, n = 1024 (arXiv:0803.4516, Def. 3).
m = floor(sqrt n), S = {i^2 : 1<=i<=m} U {2}, P(x) = 2 (-1)^(n-m-1) (m!^2/n!) prod_{i in {1..n} \\ S} (x - i)
(product over {1..n}\\S, which gives P(0) = 1 and deg P = n-m-1 as stated in the paper), dual Q(k) = (-1)^k P(k).
Layer mass mu(t) = C(n,t) |P(t)| / ||P||_1, ||P||_1 = sum_t C(n,t)|P(t)|. Everything in exact rationals.
Prints JSON (results.json) and a table. Method A: direct product. Method B (independent): divided-difference weights
C(n,t) Q(t) = c / prod_{s in T, s != t} (t - s) on T = {0} U S, with c fixed by Q(0) = 1."""
import json, math
from fractions import Fraction as F
n = 1024; m = math.isqrt(n)
S = sorted({i * i for i in range(1, m + 1)} | {2}); T = [0] + S
excl = [i for i in range(1, n + 1) if i not in set(S)]
assert len(excl) == n - m - 1
pref = F(2 * (-1) ** (n - m - 1) * math.factorial(m) ** 2, math.factorial(n))
def P(x):
    p = 1
    for i in excl: p *= (x - i)
    return pref * p
PA = {t: P(t) for t in T}
assert PA[0] == 1
assert all(P(t) == 0 for t in (3, 5, 6, 7, 8, 10, 1000))          # spot-check vanishing off T
massA = {t: math.comb(n, t) * PA[t] for t in T}                    # signed C(n,t) P(t)
# Method B
wB = {t: F(1, math.prod(t - s for s in T if s != t)) for t in T}   # C(n,t) Q(t) up to a constant
c = F(1) / wB[0]                                                    # Q(0) = P(0) = 1, C(n,0) = 1
for t in T:
    QB = c * wB[t]                                                  # = C(n,t) Q(t)
    assert QB == (-1) ** t * massA[t], t
L1 = sum(abs(v) for v in massA.values())
Qm = {t: (-1) ** t * massA[t] for t in T}                          # C(n,t) Q(t)
# moment-matching degree: largest d with sum_t C(n,t) Q(t) t^j = 0 for all 0 <= j < d
d = 0
while sum(Qm[t] * t ** d for t in T) == 0: d += 1
corr = Qm[0] - sum(Qm[t] for t in T if t > 0)                      # <Q, OR> with OR = +1 at 0, -1 elsewhere (= 2 Q(0))
rows = []
for t in T:
    mu = abs(massA[t]) / L1
    rows.append({'layer': t, 'P_sign': (massA[t] > 0) - (massA[t] < 0), 'Q_sign': (Qm[t] > 0) - (Qm[t] < 0),
                 'mass': f'{mu.numerator}/{mu.denominator}', 'mass_float': float(mu)})
tail = {f'>= {t}': float(sum(abs(massA[u]) for u in T if u >= t) / L1) for t in T[1:]}
res = {'n': n, 'm': m, 'support': T, 'num_layers': len(T), 'L1_norm_P': str(L1), 'L1_float': float(L1),
       'moment_matching_degree': d, 'pure_high_degree': d, 'orthogonal_to_degree_at_most': d - 1,
       'corr_Q_OR_unnormalized': str(corr), 'corr_normalized': float(corr / L1), 'L1_over_corr': float(L1 / corr),
       'layer0_mass': float(abs(massA[0]) / L1), 'tail_mass_layers_ge_1': float((L1 - abs(massA[0])) / L1),
       'tail_sums': tail, 'layers': rows, 'methods_agree': True}
json.dump(res, open('results.json', 'w'), indent=1)
print('n', n, 'm', m, 'layers', len(T), '||P||_1 =', float(L1), ' (paper: < 27)')
print('moment-matching degree', d, '(Q orthogonal to all polynomials of degree <=', d - 1, ')')
print('<Q,OR> =', corr, ' normalized', float(corr / L1), ' ||P||_1/<Q,OR> =', float(L1 / corr), '(paper: < 14)')
print('layer0 mass', float(abs(massA[0]) / L1), ' tail (layers >= 1)', float((L1 - abs(massA[0])) / L1))
for r in rows: print('%5d  P%+d Q%+d  %.6e' % (r['layer'], r['P_sign'], r['Q_sign'], r['mass_float']))
print('METHODS AGREE (direct product vs divided differences): exact')

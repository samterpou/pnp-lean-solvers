"""Exact approximate degree of symmetric Boolean functions, with certificates.
f : {0,1}^n -> {-1,+1} symmetric, given by its values F[0..n] on Hamming weights (Minsky-Papert symmetrization
makes the n-variate question exactly this univariate one on the grid {0..n}).
  eps_d(f) = min over real polys p, deg p <= d, of max_t |F[t] - p(t)|.
Solved EXACTLY in rationals by the discrete Remez exchange (a simplex method on the dual LP):
  dual  psi on d+2 support points S, psi(t) = 1/prod_{s in S, s != t}(t - s) (the unique, up to scale, signed measure on S
        orthogonal to all degree-<=d polys); value h = sum psi F / sum |psi|   (a lower bound on eps_d)
  primal p of degree <= d with p = F - h*sign(psi) on S (an upper bound: eps_d <= max_t |F - p|)
The run stops when the two bounds coincide, so the answer carries its own proof: the cube dual
Psi(x) = psi(|x|)/C(n,|x|) has pure high degree d+1 and correlation h with f, and p attains error h everywhere.
Usage:  python adeg.py FUNC n [--eps 1/3] [--d D] [--out cert.json]
  FUNC: OR | AND | MAJ | PARITY | THR:k (1 iff weight>=k) | EXACT:k | 'list:+1,-1,...' (n+1 values, +1 = false)
  Convention: F[t] = +1 when f = 0 (false), -1 when f = 1 (true). --d gives eps_d; --eps finds the least d with eps_d <= eps."""
import sys, json, math
from fractions import Fraction as Fr

def func(name, n):
    if name == 'OR': v = [t > 0 for t in range(n + 1)]
    elif name == 'AND': v = [t == n for t in range(n + 1)]
    elif name == 'MAJ': v = [2 * t > n for t in range(n + 1)]
    elif name == 'PARITY': v = [t % 2 == 1 for t in range(n + 1)]
    elif name.startswith('THR:'): k = int(name[4:]); v = [t >= k for t in range(n + 1)]
    elif name.startswith('EXACT:'): k = int(name[6:]); v = [t == k for t in range(n + 1)]
    elif name.startswith('list:'):
        F = [int(x) for x in name[5:].split(',')]; assert len(F) == n + 1 and set(F) <= {1, -1}; return F
    else: raise SystemExit('unknown FUNC ' + name)
    return [-1 if b else 1 for b in v]

def newton(xs, ys):                       # Newton divided differences, exact
    c = list(ys); m = len(xs)
    for j in range(1, m):
        for i in range(m - 1, j - 1, -1): c[i] = (c[i] - c[i - 1]) / (xs[i] - xs[i - j])
    return c
def neval(xs, c, t):
    r = c[-1]
    for i in range(len(c) - 2, -1, -1): r = r * (t - xs[i]) + c[i]
    return r

def solve(F, d):
    n = len(F) - 1
    if d >= n: return Fr(0), None, None, None
    m = d + 2
    S = sorted({round(n / 2 * (1 - math.cos(math.pi * i / (m - 1)))) for i in range(m)})
    pool = [t for t in range(n + 1) if t not in S]
    while len(S) < m: S.append(pool.pop(len(pool) // 2)); S.sort()
    for it in range(100000):
        psi = [Fr(1, math.prod(t - s for s in S if s != t)) for t in S]
        sg = [1 if w > 0 else -1 for w in psi]
        h = sum(w * F[t] for w, t in zip(psi, S)) / sum(abs(w) for w in psi)
        xs = [Fr(t) for t in S[:-1]]; ys = [F[t] - h * sg[i] for i, t in enumerate(S[:-1])]
        c = newton(xs, ys)                 # degree <= d interpolant on d+1 points; matches on S[-1] by construction
        err = [F[t] - neval(xs, c, t) for t in range(n + 1)]
        tstar = max(range(n + 1), key=lambda t: abs(err[t]))
        if abs(err[tstar]) <= abs(h):
            return abs(h), S, psi, (xs, c)
        e = 1 if err[tstar] > 0 else -1; es = [1 if err[t] > 0 else -1 for t in S]
        j = 0
        while j < m and S[j] < tstar: j += 1
        if j == 0:
            if es[0] == e: S[0] = tstar
            else: S = [tstar] + S[:-1]
        elif j == m:
            if es[-1] == e: S[-1] = tstar
            else: S = S[1:] + [tstar]
        else:
            if es[j - 1] == e: S[j - 1] = tstar
            else: S[j] = tstar
    raise RuntimeError('no convergence')

def main():
    a = sys.argv[1:]; name, n = a[0], int(a[1]); F = func(name, n)
    eps = Fr(a[a.index('--eps') + 1]) if '--eps' in a else None
    out = a[a.index('--out') + 1] if '--out' in a else None
    if '--d' in a: ds = [int(a[a.index('--d') + 1])]
    elif eps is not None:                  # eps_d is non-increasing in d: binary search for the least d with eps_d <= eps
        hi = 1                             # doubling first: large d means huge rationals, so stay small
        while hi < n and solve(F, hi)[0] > eps: hi *= 2
        hi = min(hi, n); lo = hi // 2 if hi > 1 else 0
        while lo < hi:
            mid = (lo + hi) // 2
            if solve(F, mid)[0] <= eps: hi = mid
            else: lo = mid + 1
        ds = [lo]; prev = solve(F, lo - 1)[0] if lo else None
    else: ds = range(0, n + 1)
    for d in ds:
        val, S, psi, P = solve(F, d)
        print('d=%d  eps_d = %s ~ %.10f' % (d, val if val.denominator < 10 ** 12 else '(exact, see cert)', float(val)), flush=True)
        if eps is None or val <= eps or d == n:
            if out:
                certs = []
                for dd in ([d - 1, d] if (eps is not None and d > 0) else [d]):
                    v_, S_, psi_, P_ = solve(F, dd)
                    if S_ is None: certs.append({'d': dd, 'eps_d': '0', 'trivial': 'd >= n: exact interpolation'}); continue
                    tot = sum(abs(w) for w in psi_)
                    certs.append({'d': dd, 'eps_d': str(v_), 'support': S_, 'psi': [str(w / tot) for w in psi_],
                                  'poly_newton_nodes': [str(x) for x in P_[0]], 'poly_newton_coeffs': [str(x) for x in P_[1]]})
                json.dump({'func': name, 'n': n, 'F': F, 'eps': str(eps) if eps is not None else None, 'certs': certs},
                          open(out, 'w'), indent=1)
            if eps is not None:
                print('RESULT: %s-approximate degree of %s on %d bits = %d (eps_%d = %.10f%s)' % (
                    eps, name, n, d, d, float(val), ', eps_%d = %.10f' % (d - 1, float(prev)) if d else ''))
            break
        prev = val

if __name__ == '__main__': main()

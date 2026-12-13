"""eigcert.py <Main.orig> <out Main.lean>: solver for the 'step (step u)' eigenvalue-certificate family
(attack-line pieces: grid i<=a, j<=b, k<=c; val = decide (p <= i+k ∧ q <= j+k); find B <= bound, u, v).
Parses the `let x : ℕ := expr` lines, builds the weighted boundary matrix M, takes lambda = rho(M^2),
picks B with B-1 < lambda <= B, finds integer u (exact nullspace if lambda is an integer, else rounded
Perron vector) and integer v > 0 with M^2 v <= B v (LP), verifies both exactly, writes a `decide` proof.
Exit 0 = wrote <out>; 1 = template mismatch or no certificate (e.g. lambda > bound: the row may be false)."""
import json, math, re, sys
from fractions import Fraction
import numpy as np

TEMPLATE = ["let val := fun (i j k : ℕ) => decide (p ≤ i+k ∧ q ≤ j+k)",
            "let step := fun (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) =>",
            "∃ (B : ℕ) (u v : ℕ → ℕ → ℕ → ℕ), 0 < B ∧ B ≤ (a+b+c)^2 ∧",
            "(0 < u i j k → (B-1)*u i j k < step (step u) i j k) ∧",
            "step (step v) i j k ≤ B*v i j k := by"]


def ev(expr, env):
    e = expr.replace("/", "//")
    if not re.fullmatch(r"[\sa-z0-9+\-*/()]+", e):
        raise ValueError(expr)
    return int(eval(e, {"__builtins__": {}}, dict(env)))


def main(src, out):
    t = open(src, encoding="utf-8").read()
    if not all(s in t for s in TEMPLATE):
        print("eigcert: template mismatch"); return 1
    env = {}
    for name, expr in re.findall(r"(?:^|: )let ([abcpq]) : ℕ := (.+)$", t, re.M):
        env[name] = ev(expr, env)
    if set(env) != {"a", "b", "c", "p", "q"}:
        print("eigcert: could not read a,b,c,p,q"); return 1
    a, b, c, p, q = (env[x] for x in "abcpq")
    W1, W2 = b + 1, c + 1
    pts = [(i, j, k) for i in range(a + 1) for j in range(b + 1) for k in range(c + 1)]
    ix = {x: n for n, x in enumerate(pts)}
    N = len(pts)
    val = lambda i, j, k: (p <= i + k) and (q <= j + k)
    sub = lambda x: x - 1 if x > 0 else 0
    M = [[0] * N for _ in range(N)]
    for (i, j, k) in pts:
        r = ix[(i, j, k)]
        for nb, w in [((i + 1, j, k), a - i), ((sub(i), j, k), i), ((i, j + 1, k), b - j), ((i, sub(j), k), j),
                      ((i, j, k + 1), c - k), ((i, j, sub(k)), k)]:
            if w and val(i, j, k) != val(*nb):
                M[r][ix[nb]] += w
    M2 = [[sum(M[r][t_] * M[t_][s] for t_ in range(N)) for s in range(N)] for r in range(N)]
    A2 = np.array(M2, dtype=float)
    lam = max(np.linalg.eigvals(A2).real)
    bound = (a + b + c) ** 2
    near = round(lam)
    B = near if abs(lam - near) < 1e-7 else math.ceil(lam)
    if B < 1 or B > bound:
        print(f"eigcert: lambda={lam:.6f}, B={B} exceeds bound {bound}"); return 1
    mul = lambda x: [sum(M2[r][s] * x[s] for s in range(N)) for r in range(N)]
    okU = lambda u: any(x > 0 for x in u) and max(u) < 2**32 and all(
        (B - 1) * u[r] < y for r, (y) in enumerate(mul(u)) if u[r] > 0)
    okV = lambda v: all(0 < x < 2**32 for x in v) and all(y <= B * v[r] for r, y in enumerate(mul(v)))
    u = None
    if B == near and abs(lam - near) < 1e-7:   # integer eigenvalue: exact eigenvector needed
        import sympy as sp
        for vec in (sp.Matrix(M2) - B * sp.eye(N)).nullspace():
            vv = list(vec)
            if all(x >= 0 for x in vv) or all(x <= 0 for x in vv):
                vv = [abs(x) for x in vv]
                den = sp.ilcm(*[sp.fraction(x)[1] for x in vv])
                cand = [int(x * den) for x in vv]
                if okU(cand):
                    u = cand; break
    if u is None:
        w, V = np.linalg.eig(A2)
        top = V[:, int(np.argmax(w.real))].real
        top = np.abs(top) if top.sum() >= 0 else np.abs(-top)
        for scale in (10**3, 10**5, 10**7):
            cand = [int(round(x * scale)) for x in top]
            if okU(cand):
                u = cand; break
    if u is None:
        print("eigcert: no u"); return 1
    from scipy.optimize import linprog
    v = None
    for slack in (0, 1e-6):
        res = linprog(np.ones(N), A_ub=A2 - (B - slack) * np.eye(N), b_ub=np.zeros(N), bounds=[(1, None)] * N,
                      method="highs")
        if res.status != 0:
            continue
        for lim in (1000, 10**5):
            fr = [Fraction(x).limit_denominator(lim) for x in res.x]
            den = 1
            for x in fr:
                den = den * x.denominator // math.gcd(den, x.denominator)
            cand = [int(x * den) for x in fr]
            if okV(cand):
                v = cand; break
        if v:
            break
    if v is None:
        print("eigcert: no v"); return 1
    assert all(pts[n] == (n // (W1 * W2), (n % (W1 * W2)) // W2, n % W2) for n in range(N))
    wi = next(n for n in range(N) if u[n] > 0)
    i0, j0, k0 = pts[wi]
    idx = f"i*{W1 * W2} + j*{W2} + k"
    body = (f"  exact ⟨{B}, fun i j k => ({u} : List ℕ).getD ({idx}) 0,\n"
            f"    fun i j k => ({v} : List ℕ).getD ({idx}) 0,\n"
            f"    by decide, by decide, ⟨{i0}, by decide, {j0}, by decide, {k0}, by decide, by decide⟩, by decide⟩")
    k_ = t.rfind(":= by\n  sorry")
    open(out, "w", encoding="utf-8", newline="\n").write(t[:k_] + ":= by\n" + body + "\n")
    print(f"eigcert: a,b,c,p,q={a},{b},{c},{p},{q} lambda={lam:.4f} B={B} N={N}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))

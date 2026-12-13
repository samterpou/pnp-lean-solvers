"""eigcert2.py <Main.orig> <out Main.lean>: 2-D 'cross (cross u)' eigenvalue-certificate family
(attack-line pieces with lets k, a, b, t and
  cross f i j = [s=t] i f(i-1,j) + [s+1=t] (a-i) f(i+1,j) + [s-k<t<=s] j f(i,j-1) + [s<t<=s+k] (b-j) f(i,j+1), s=i+k j).
Same certificate as eigcert.py: B with B-1 < lambda(M^2) <= B, integer u (exact or rounded), v > 0 by LP; decide proof."""
import math, re, sys
from fractions import Fraction
import numpy as np

TEMPLATE = ["let cross := fun (f : ℕ → ℕ → ℕ) (i j : ℕ) =>",
            "let s := i + k*j",
            "(if s = t then i * f (i-1) j else 0) +",
            "(if s+1 = t then (a-i) * f (i+1) j else 0) +",
            "(if s-k < t ∧ t ≤ s then j * f i (j-1) else 0) +",
            "(if s < t ∧ t ≤ s+k then (b-j) * f i (j+1) else 0)",
            "∃ (B : ℕ) (u v : ℕ → ℕ → ℕ), 0 < B ∧ B ≤ (a+b)^2 ∧",
            "(∃ x : Fin (a+1), ∃ y : Fin (b+1), 0 < u x.val y.val) ∧",
            "(0 < u i j → (B-1) * u i j < cross (cross u) i j) ∧",
            "cross (cross v) i j ≤ B * v i j := by"]


class N(int):
    """natural number with Lean's truncated subtraction and floor division"""
    def __new__(cls, v): return int.__new__(cls, max(0, int(v)))
    def __add__(s, o): return N(int(s) + int(o))
    __radd__ = __add__
    def __sub__(s, o): return N(int(s) - int(o))
    def __rsub__(s, o): return N(int(o) - int(s))
    def __mul__(s, o): return N(int(s) * int(o))
    __rmul__ = __mul__
    def __floordiv__(s, o): return N(int(s) // int(o)) if int(o) else N(0)
    def __rfloordiv__(s, o): return N(int(o) // int(s)) if int(s) else N(0)
    def __pow__(s, o): return N(int(s) ** int(o))


def ev(expr, env):
    if not re.fullmatch(r"[\sa-z0-9+\-*/()^]+", expr):
        raise ValueError(expr)
    e = re.sub(r"\b(\d+)\b", r"N(\1)", expr.replace("/", "//").replace("^", "**"))
    return N(eval(e, {"__builtins__": {}, "N": N}, dict(env)))


def main(src, out):
    t_ = open(src, encoding="utf-8").read()
    if not all(s in t_ for s in TEMPLATE):
        print("eigcert2: template mismatch"); return 1
    env = {}
    for name, expr in re.findall(r"(?:^|: )let ([kabt]) : ℕ := (.+)$", t_, re.M):
        env[name] = ev(expr, env)
    m = re.search(r"^let t := (.+)$", t_, re.M)
    if m:
        env["t"] = ev(m.group(1), env)
    if set(env) != {"k", "a", "b", "t"}:
        print("eigcert2: could not read k,a,b,t", env); return 1
    k, a, b, t = (env[x] for x in "kabt")
    W = b + 1
    pts = [(i, j) for i in range(a + 1) for j in range(b + 1)]
    ix = {x: n for n, x in enumerate(pts)}
    Nn = len(pts)

    def cross_row(i, j):
        """the linear form f -> cross f i j, as {grid point: coefficient}; out-of-grid reads get coefficient 0"""
        i, j = N(i), N(j)
        s = i + k * j
        terms = {}
        def add(pt, c):
            if c and pt in ix:
                terms[pt] = terms.get(pt, 0) + int(c)
            elif c:
                raise ValueError(f"nonzero weight off grid at {pt}")
        if s == t: add((int(i - 1), int(j)), i)
        if s + 1 == t: add((int(i + 1), int(j)), a - i)
        if (s - k) < t and t <= s: add((int(i), int(j - 1)), j)
        if s < t and t <= s + k: add((int(i), int(j + 1)), b - j)
        return terms

    M = [[0] * Nn for _ in range(Nn)]
    for (i, j) in pts:
        for pt, c in cross_row(i, j).items():
            M[ix[(i, j)]][ix[pt]] += c
    M2 = [[sum(M[r][q] * M[q][s_] for q in range(Nn)) for s_ in range(Nn)] for r in range(Nn)]
    A2 = np.array(M2, dtype=float)
    lam = max(np.linalg.eigvals(A2).real) if Nn else 0
    bound = (a + b) ** 2
    near = round(lam)
    integral = abs(lam - near) < 1e-7
    B = near if integral else math.ceil(lam)
    if B < 1:
        B = 1
    if B > bound:
        print(f"eigcert2: lambda={lam:.6f}, B={B} exceeds bound {bound}"); return 1
    mul = lambda x: [sum(M2[r][s_] * x[s_] for s_ in range(Nn)) for r in range(Nn)]
    okU = lambda u: any(x > 0 for x in u) and max(u) < 2**32 and all(
        (B - 1) * u[r] < y for r, y in enumerate(mul(u)) if u[r] > 0)
    okV = lambda v: all(0 < x < 2**32 for x in v) and all(y <= B * v[r] for r, y in enumerate(mul(v)))
    u = None
    if integral:
        import sympy as sp
        for vec in (sp.Matrix(M2) - B * sp.eye(Nn)).nullspace():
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
        top = np.abs(top)
        for scale in (10**3, 10**5, 10**7):
            cand = [int(round(x * scale)) for x in top]
            if okU(cand):
                u = cand; break
    if u is None:
        print(f"eigcert2: no u (lambda={lam:.6f})"); return 1
    from scipy.optimize import linprog
    v = None
    for slack in (0, 1e-6):
        res = linprog(np.ones(Nn), A_ub=A2 - (B - slack) * np.eye(Nn), b_ub=np.zeros(Nn), bounds=[(1, None)] * Nn,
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
        print("eigcert2: no v"); return 1
    wi = next(n for n in range(Nn) if u[n] > 0)
    i0, j0 = pts[wi]
    idx = f"i*{W} + j"
    body = (f"  exact ⟨{B}, fun i j => ({u} : List ℕ).getD ({idx}) 0,\n"
            f"    fun i j => ({v} : List ℕ).getD ({idx}) 0,\n"
            f"    by decide, by decide, ⟨⟨{i0}, by decide⟩, ⟨{j0}, by decide⟩, by decide⟩, by decide⟩")
    kk = t_.rfind(":= by\n  sorry")
    open(out, "w", encoding="utf-8", newline="\n").write(t_[:kk] + ":= by\n" + body + "\n")
    print(f"eigcert2: k,a,b,t={k},{a},{b},{t} lambda={lam:.4f} B={B} N={Nn}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))

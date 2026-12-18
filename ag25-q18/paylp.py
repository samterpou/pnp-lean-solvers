"""og-9b47f7e69cdc, step 2: the pay LP of og-791ce6a5d2c7 (scaled by 65535):
   maximise  sum_{a in gap(X,Y,Z)} w_a + 3 * sum_{i in A \\ (X∪Y∪Z)} r_i
   s.t.      sum_{a in f s} w_a + sum_{i in s} r_i <= 1   for every row set s,   w, r >= 0.
Only closed row sets matter (a row set s and its closure s' have the same column set, f s ⊆ f s' and s ⊆ s'), so the
constraints are the 360,907 closed sets (s = all rows has no columns: it only bounds sum r <= 1).
Row generation with HiGHS, then the exact optimum: the final basis solved in rationals (python-flint), primal checked
exactly against ALL closed sets, dual y >= 0 checked exactly on every variable, primal value = dual value.
Integer tables: (w, r) scaled by 65535 and floored stays feasible (constraints <= 65535); the pay inequality of the
statement is  655350 < sum_gap w + 3 * sum r.
"""
import json, itertools
import numpy as np, scipy.sparse as sp, highspy, flint
from fractions import Fraction as Fr

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
     142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
     538452098, 539017476, 541132296, 545392688]
def z(i, j): return (M[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
def cols(S): return [j for j in range(30) if S & ZR[j] == S]
CLOSED = sorted(s for s in seen if s)          # nonempty closed row sets (FULL has no columns)
NS = len(CLOSED)
CELLS = [(i, j) for i in range(1, 25) for j in range(30) if z(i, j)]   # allowed cells off row 0 (gap lives here)
CID = {c: k for k, c in enumerate(CELLS)}; NCELL = len(CELLS)
I, J = [], []
for k, s in enumerate(CLOSED):
    cs = cols(s)
    for i in range(1, 25):
        if s >> i & 1:
            for j in cs: I.append(k); J.append(CID[(i, j)])
KC = sp.csr_matrix((np.ones(len(I)), (I, J)), shape=(NS, NCELL))       # closed set x cell (f s)
KR = sp.csr_matrix(np.array([[(s >> i) & 1 for i in range(25)] for s in CLOSED], dtype=float))   # closed set x row
A_ = frozenset({0, 1, 5, 6, 13, 23})
fA = {(i, j) for i in A_ for j in cols(sum(1 << t for t in A_))}

def f(S): return {(i, j) for i in S for j in cols(sum(1 << t for t in S))}
def gap(X, Y, Z):
    cov = fA | f(X) | f(Y) | f(Z)
    return [c for c in CELLS if c not in cov]
def rrows(X, Y, Z): return sorted(A_ - set(X) - set(Y) - set(Z))

def pay_vector(t):
    """objective coefficients over the variable vector (w over CELLS, r over 25 rows)"""
    X, Y, Z = t
    c = np.zeros(NCELL + 25)
    for a in gap(X, Y, Z): c[CID[a]] = 1
    for i in rrows(X, Y, Z): c[NCELL + i] = 3
    return c

ROWMAT = sp.hstack([KC, KR]).tocsr()      # closed sets x (cells + rows)

def solve(objs, mode, cap=None, exact=False):
    """objs: list of objective vectors (one per triple).
    mode 'single': max objs[0].x;  'maxmin': max t, t <= obj_k.x;  'sumcap': max sum u_k, u_k <= obj_k.x, u_k <= cap.
    Returns (value, x vector over cells+rows, per-objective pays, exact info)."""
    nv = NCELL + 25; K = len(objs)
    extra = 0 if mode == 'single' else (1 if mode == 'maxmin' else K)
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('primal_feasibility_tolerance', 1e-10); h.setOptionValue('dual_feasibility_tolerance', 1e-10)
    h.changeObjectiveSense(highspy.ObjSense.kMaximize)
    INF = highspy.kHighsInf
    cost = objs[0] if mode == 'single' else np.zeros(nv)
    used = np.zeros(nv, bool)
    for o in objs: used |= o > 0
    for v in range(nv):
        h.addVar(0, INF if used[v] else 0)
    h.changeColsCost(nv, np.arange(nv, dtype=np.int32), cost)
    if mode == 'maxmin':
        h.addVar(-INF, INF); h.changeColCost(nv, 1.0)
        for o in objs:                                   # t - o.x <= 0
            idx = np.r_[np.where(o > 0)[0], nv]; val = np.r_[-o[o > 0], 1.0]
            h.addRow(-INF, 0, len(idx), idx.astype(np.int32), val)
    elif mode == 'sumcap':
        for k, o in enumerate(objs):
            h.addVar(0, cap); h.changeColCost(nv + k, 1.0)
            idx = np.r_[np.where(o > 0)[0], nv + k]; val = np.r_[-o[o > 0], 1.0]
            h.addRow(-INF, 0, len(idx), idx.astype(np.int32), val)
    base_rows = h.getNumRow()
    pool = []
    # initial pool: the closed sets with the most gap cells
    score = ROWMAT @ used.astype(float)
    init = list(np.argsort(-score)[:1500])
    def add(rows_):
        for k in rows_:
            r = ROWMAT[k]; m = used[r.indices]
            if not m.any(): continue
            h.addRow(-INF, 1.0, int(m.sum()), r.indices[m].astype(np.int32), r.data[m]); pool.append(int(k))
    add(init)
    while True:
        h.run()
        x = np.array(h.getSolution().col_value)[:nv]
        act = ROWMAT @ x
        viol = np.where(act > 1 + 1e-9)[0]
        if len(viol) == 0: break
        add(list(viol[np.argsort(-act[viol])][:500]))
    val = h.getInfo().objective_function_value
    pays = [float(o @ x) for o in objs]
    info = None
    if exact:
        info = exact_single(h, objs[0], nv, base_rows, pool) if mode == 'single' else None
    return val, x, pays, info


def exact_single(h, c, nv, base_rows, pool):
    """exact optimum of the 'single' LP from the final basis; checks against all closed sets"""
    bs = h.getBasis(); B = highspy.HighsBasisStatus.kBasic
    bcols = [k for k in range(nv) if bs.col_status[k] == B]
    tight = [r for r in range(h.getNumRow()) if bs.row_status[r] != B]
    if len(bcols) != len(tight): return {'status': 'nonsquare %d %d' % (len(tight), len(bcols))}
    rowsets = [pool[r - base_rows] for r in tight]
    Mt = flint.fmpq_mat([[int(ROWMAT[s, v]) for v in bcols] for s in rowsets])
    xb = Mt.solve(flint.fmpq_mat([[1] for _ in rowsets]))
    xs = {v: Fr(int(xb[k, 0].p), int(xb[k, 0].q)) for k, v in enumerate(bcols)}
    assert all(t >= 0 for t in xs.values())
    # primal feasibility on ALL closed sets, exactly (common denominator, integer arithmetic)
    from math import lcm
    D = lcm(*[t.denominator for t in xs.values()]) if xs else 1
    xi = np.zeros(nv, dtype=object)
    for v, t in xs.items(): xi[v] = int(t * D)
    xf = np.array([float(t) for t in xi])
    act = ROWMAT @ xf
    near = np.where(act > D * (1 - 1e-6))[0]
    for s in near:
        r = ROWMAT[s]
        assert sum(int(xi[v]) for v in r.indices) <= D, ('primal', s)
    val = sum(int(c[v]) * t for v, t in xs.items())
    yb = Mt.transpose().solve(flint.fmpq_mat([[int(c[v])] for v in bcols]))
    y = {s: Fr(int(yb[k, 0].p), int(yb[k, 0].q)) for k, s in enumerate(rowsets)}
    assert all(t >= 0 for t in y.values())
    # dual feasibility for every variable: sum_s y_s A[s,v] >= c_v
    for v in range(nv):
        if c[v] == 0 and v not in xs: continue
        lhs = sum(t * int(ROWMAT[s, v]) for s, t in y.items())
        assert lhs >= int(c[v]), ('dual', v)
    dual = sum(y.values())
    assert dual == val
    return {'status': 'ok', 'value': str(val), 'value_float': float(val), 'near_checked': int(len(near)),
            'x': {int(v): str(t) for v, t in xs.items() if t}, 'y': {int(CLOSED[s]): str(t) for s, t in y.items() if t}}


def integer_table(x):
    """floor(65535 x): feasible for the integer statement (every constraint stays <= 65535)"""
    W = np.floor(x * 65535 + 1e-9).astype(np.int64)
    act = ROWMAT @ W.astype(float)
    assert act.max() <= 65535 + 1e-6
    return W

def int_pay(W, t):
    X, Y, Z = t
    return int(sum(W[CID[a]] for a in gap(X, Y, Z)) + 3 * sum(W[NCELL + i] for i in rrows(X, Y, Z)))

def check_table_exact(W):
    """exact integer check of every constraint over all nonempty closed sets"""
    for k in range(NS):
        r = ROWMAT[k]
        if int(sum(int(W[v]) for v in r.indices)) > 65535: return False
    return int(sum(int(W[NCELL + i]) for i in range(25))) <= 65535

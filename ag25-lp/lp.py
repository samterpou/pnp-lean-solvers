"""Exact LP maxima f(x0, s) = max E(x0) for og-1353100f1dde.

LP (opening O, cell x0, integer s):  w_B >= 0 on the usable closed boxes,
   sum w = 12,  sum area(B) w_B = s + 526,
   cover:  [x in O] + sum_{B ∋ x} w_B >= 1   (580 cells),
   rows:   [i in O] + sum_{B ∋ i} w_B >= floor(i),
   maximise E(x0) = [x0 in O] + sum_{B ∋ x0} w_B - 1.
Float column generation with HiGHS, then an exact certificate: the final basis is solved in rationals (primal w and
dual y), primal feasibility is checked exactly, dual feasibility is checked on ALL boxes (float filter with a rigorous
error margin, exact rational recheck of every box near the margin), and primal value == dual bound.
Usage: python lp.py OPENING REP_FROM REP_TO OUT.jsonl     (reps indexed in orbits.json order)
"""
import sys, json, time, numpy as np, scipy.sparse as sp, highspy
from fractions import Fraction as Fr
import flint
from base import load

boxes, area, Ac, Ar, info = load()
NB, NC = Ac.shape
o = int(sys.argv[1]); r0, r1 = int(sys.argv[2]), int(sys.argv[3]); out = sys.argv[4]
OP = info['openings'][o]
inO_cell = np.zeros(NC, int); inO_cell[OP['cells']] = 1
inO_row = np.array([(OP['rows'] >> i) & 1 for i in range(25)])
floor = np.array(info['floor'])
# full constraint matrix A (rows: sum, area, 580 cover, 25 rows) x NB columns, CSC
A = sp.vstack([sp.csr_matrix(np.ones((1, NB))), sp.csr_matrix(area.reshape(1, -1).astype(float)),
               Ac.T.tocsr(), Ar.T.tocsr()]).tocsc()
NR = A.shape[0]
Aabs_ok = True  # all entries nonnegative
lo_cover = 1 - inO_cell
lo_rows = floor - inO_row
INF = highspy.kHighsInf
M = 1e4

def row_bounds(s):
    lo = np.concatenate([[12, s + 526], lo_cover, lo_rows]).astype(float)
    hi = np.concatenate([[12, s + 526], np.full(NC + 25, INF)])
    return lo, hi

class Master:
    def __init__(self, init_cols, s):
        self.h = highspy.Highs(); self.h.setOptionValue('output_flag', False)
        self.h.setOptionValue('primal_feasibility_tolerance', 1e-10)
        self.h.setOptionValue('dual_feasibility_tolerance', 1e-10)
        self.h.changeObjectiveSense(highspy.ObjSense.kMaximize)
        lo, hi = row_bounds(s)
        self.h.addRows(NR, lo, hi, 0, np.zeros(NR, dtype=np.int32), np.array([], dtype=np.int32), np.array([]))
        # artificials: +/- on the two equalities, + on every >= row (cost -M)
        self.cols = []  # box index per master column, -1 for artificial
        art = [(0, 1.0), (0, -1.0), (1, 1.0), (1, -1.0)] + [(r, 1.0) for r in range(2, NR)]
        for (r, v) in art:
            self.h.addCol(-M, 0, INF, 1, np.array([r], dtype=np.int32), np.array([v]))
            self.cols.append(-1)
        self.inpool = np.zeros(NB, bool)
        self.add(init_cols, None)

    def add(self, idx, cost):
        idx = [b for b in idx if not self.inpool[b]]
        if not idx: return 0
        sub = A[:, idx]
        c = np.zeros(len(idx)) if cost is None else cost[idx]
        self.h.addCols(len(idx), c, np.zeros(len(idx)), np.full(len(idx), INF), sub.nnz,
                       sub.indptr[:-1].astype(np.int32), sub.indices.astype(np.int32), sub.data)
        self.cols += idx; self.inpool[idx] = True
        return len(idx)

    def set_obj(self, cost):
        n = len(self.cols); c = np.array([cost[b] if b >= 0 else -M for b in self.cols])
        self.h.changeColsCost(n, np.arange(n, dtype=np.int32), c)

    def set_s(self, s):
        self.h.changeRowBounds(1, s + 526, s + 526)

    def solve(self, cost):
        while True:
            self.h.run()
            sol = self.h.getSolution()
            y = np.array(sol.row_dual)
            red = cost - A.T @ y          # reduced costs of all boxes (max problem: want <= 0)
            red[self.inpool] = -1
            cand = np.where(red > 1e-9)[0]
            if len(cand) == 0: return sol, y
            cand = cand[np.argsort(-red[cand])][:300]
            self.add(list(cand), cost)

def exact_certificate(ms, cost, s, x0):
    """Solve the final basis exactly; return (value Fraction, cert dict) or raise."""
    h = ms.h; basis = h.getBasis()
    cs = list(basis.col_status); rs = list(basis.row_status)
    B = highspy.HighsBasisStatus.kBasic
    bcols = [k for k, st in enumerate(cs) if st == B]
    nbrows = [r for r, st in enumerate(rs) if st != B]
    if any(ms.cols[k] < 0 for k in bcols):
        # an artificial in the basis: must be at zero; drop it only if degenerate
        sol = h.getSolution()
        if any(abs(sol.col_value[k]) > 1e-12 for k in bcols if ms.cols[k] < 0): raise RuntimeError('artificial')
    bx = [ms.cols[k] for k in bcols if ms.cols[k] >= 0]
    lo, hi = row_bounds(s)
    # primal: rows in nbrows tight at their (lower) bound; unknowns: bx
    sub = A[:, bx].toarray()
    Mt = flint.fmpq_mat([[int(v) for v in sub[r]] for r in nbrows])
    rhs = flint.fmpq_mat([[int(lo[r])] for r in nbrows])
    if Mt.nrows() != Mt.ncols():
        # degenerate artificial case: least-squares-free fallback via sympy-free elimination
        raise RuntimeError('nonsquare %d x %d' % (Mt.nrows(), Mt.ncols()))
    w = Mt.solve(rhs)
    wv = [Fr(int(w[k, 0].p), int(w[k, 0].q)) for k in range(len(bx))]
    if any(v < 0 for v in wv): raise RuntimeError('negative w')
    # exact primal feasibility of all rows
    act = [Fr(0)] * NR
    for k, b in enumerate(bx):
        col = A[:, b]
        for r, v in zip(col.indices, col.data): act[r] += wv[k] * int(v)
    for r in range(NR):
        if act[r] < Fr(int(lo[r])) or (r < 2 and act[r] != Fr(int(lo[r]))): raise RuntimeError('primal row %d' % r)
    val = sum(wv[k] * int(cost[b]) for k, b in enumerate(bx)) + int(inO_cell[x0]) - 1
    # dual: y on nbrows with  y^T A_b = cost_b  for basic boxes
    yt = Mt.transpose().solve(flint.fmpq_mat([[int(cost[b])] for b in bx]))
    y = [Fr(0)] * NR
    for k, r in enumerate(nbrows): y[r] = Fr(int(yt[k, 0].p), int(yt[k, 0].q))
    for r in range(2, NR):
        if y[r] > 0: raise RuntimeError('dual sign row %d' % r)
    # dual feasibility on all boxes: red_b = cost_b - y.A_b <= 0
    yf = np.array([float(v) for v in y]); yabs = np.abs(yf)
    red = cost - A.T @ yf; mag = 1 + np.abs(cost) + A.T @ yabs
    near = np.where(red > -1e-9 * mag)[0]
    for b in near:
        col = A[:, b]
        rb = Fr(int(cost[b])) - sum(y[r] * int(v) for r, v in zip(col.indices, col.data))
        if rb > 0: raise RuntimeError('dual infeasible box %d' % b)
    dual = sum(y[r] * Fr(int(lo[r])) for r in range(NR)) + int(inO_cell[x0]) - 1
    if dual != val: raise RuntimeError('gap %s vs %s' % (val, dual))
    cert = {'basis_boxes': [int(b) for b in bx], 'tight_rows': [int(r) for r in nbrows], 'near_checked': int(len(near))}
    return val, cert

SRANGE = range(63, 123) if len(sys.argv) < 6 else [int(t) for t in sys.argv[5].split(",")]
def main():
    reps = OP['reps'][r0:r1]
    init = list(np.where(area >= 50)[0])
    ms = None
    fo = open(out, 'a')
    for x0 in reps:
        cost = Ac[:, x0].toarray().ravel()
        for s in SRANGE:
            t = time.time()
            if ms is None: ms = Master(init, s)
            ms.set_s(s); ms.set_obj(cost)
            sol, y = ms.solve(cost)
            fval = h_obj = ms.h.getInfo().objective_function_value + inO_cell[x0] - 1
            try:
                val, cert = exact_certificate(ms, cost, s, x0); ok = True; err = ''
            except Exception as e:
                val, cert, ok, err = None, None, False, str(e)
            rec = {'o': o, 'x0': x0, 'cell': info['cells'][x0], 's': s, 'float': fval, 'exact': str(val) if ok else None,
                   'U': (val.numerator // val.denominator) if ok else None, 'err': err, 'pool': len(ms.cols),
                   'sec': round(time.time() - t, 2), 'cert': cert}
            fo.write(json.dumps(rec) + '\n'); fo.flush()

if __name__ == '__main__':
    main()

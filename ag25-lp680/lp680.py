"""og-a60423b1f5b5: fractional relaxation of og-f401d070a2e3 at total area 680, per orbit representative of the
closed area-54 boxes (og-c47a2a178666) and per mixture area (40, 41).

Statement of og-f401d070a2e3: 14 closed slots (R t, C t) on the fixed AG25 table (column 25 allowed); slot 0 has row 1
in, rows 0 and 3 out, area > 48; slot 1 has at most 8 rows; some slot has area 54; some slot has area in [40,44);
every zero of the table is covered; total area 680.

Relaxation asked: the representative B fixed (weight 1) in one slot; a distinct slot is a unit mixture of closed boxes of
the given area; the other twelve slots are unit mixtures, each keeping its own slot rule. Slots 2..13 have no rule, so
their mixtures pool into one mixture of weight k. Placements (B slot, mixture slot), mixture never in slot 0 (area > 48):
  free/free, free/1, 1/free, and if B fits slot 0's rule: 0/free, 0/1.
For each placement we solve  max t  s.t.  slot-mixture sums, total area = 680, and for every zero x:
  [x in B] + (mass covering x) >= t.
t* >= 1: feasible, and the optimal weights are an exact rational witness (every zero covered at least t* >= 1).
t* < 1: the exact dual is a certificate that no feasible weighting exists for that placement.
Exactness: HiGHS column generation, then the final basis solved in rationals (python-flint); primal feasibility checked
exactly; dual feasibility (reduced cost <= 0) checked exactly on every (slot, box) column; primal = dual.
Usage: python lp680.py REP_FROM REP_TO OUT.jsonl
"""
import sys, json, time
import numpy as np, scipy.sparse as sp, highspy, flint
from fractions import Fraction as Fr

M_ = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
      142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
      538452098, 539017476, 541132296, 545392688]
def z(i, j): return (M_[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
def cols_of(S): return [j for j in range(30) if S & ZR[j] == S]
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
BOX = []
for S in sorted(seen):
    c = cols_of(S); cl = FULL
    for j in c: cl &= ZR[j]
    if S and c and cl == S: BOX.append((S, tuple(c)))
assert len(BOX) == 360905
ZEROS = [(i, j) for i in range(25) for j in range(30) if z(i, j)]; ZID = {x: k for k, x in enumerate(ZEROS)}
NB, NZ = len(BOX), len(ZEROS)
nrow = np.array([bin(S).count('1') for S, c in BOX]); area = np.array([bin(S).count('1') * len(c) for S, c in BOX])
I, J = [], []
for b, (S, c) in enumerate(BOX):
    for i in range(25):
        if S >> i & 1:
            for j in c: I.append(b); J.append(ZID[(i, j)])
COV = sp.csr_matrix((np.ones(len(I)), (I, J)), shape=(NB, NZ))      # box x zero incidence
has = lambda i: np.array([(S >> i) & 1 for S, c in BOX], bool)
ELIG0 = has(1) & ~has(0) & ~has(3) & (area > 48)
ELIG1 = nrow <= 8
REPS = """1.2.5.7.10.11 2.3.5.8.10.11 3.4.6.8.10.11 0.4.6.9.10.11 0.1.7.9.10.11 1.4.5.6.10.12 1.3.6.7.10.12 0.3.7.8.10.12
2.4.5.9.10.12 0.2.8.9.10.12 4.8.9.10.11.15 3.6.8.10.12.15 2.5.6.11.12.15 2.7.9.10.13.15 1.5.8.11.13.15 0.7.8.12.13.15
1.6.7.10.14.15 0.6.9.11.14.15 4.5.7.12.14.15 3.5.9.13.14.15 1.2.7.10.15.16 0.4.9.11.15.16 2.3.6.12.15.16 6.7.10.12.15.16
0.1.8.13.15.16 7.8.10.13.15.16 8.9.11.13.15.16 3.4.5.14.15.16 5.9.11.14.15.16 5.6.12.14.15.16 2.4.9.10.15.17 0.2.6.11.15.17
6.9.10.11.15.17 0.3.8.12.15.17 6.8.11.12.15.17 1.3.5.13.15.17 5.8.12.13.15.17 1.4.7.14.15.17 7.9.10.14.15.17 5.7.13.14.15.17
2.4.10.11.15.16 0.2.11.12.15.16 0.3.12.13.15.16 1.4.10.14.15.16 1.3.13.14.15.16 3.4.10.12.15.17 2.3.10.13.15.17
1.2.11.13.15.17 0.1.11.14.15.17 0.4.12.14.15.17 9.13.14.15.16.20 8.11.13.15.17.20 7.10.11.16.17.20 7.12.14.15.18.20
6.10.13.16.18.20 5.12.13.17.18.20 6.11.12.15.19.20 5.11.14.16.19.20 9.10.12.17.19.20
8.10.14.18.19.20""".split()
assert len(REPS) == 60 and len(set(REPS)) == 60
BID = {S: b for b, (S, c) in enumerate(BOX)}


def rep_box(r):
    S = sum(1 << int(t) for t in r.split('.'))
    b = BID[S]; assert area[b] == 54
    return b


def solve_case(rb, groups, k_free):
    """groups: list of (name, eligibility mask, weight). Returns dict with exact t*, cert, status."""
    G = len(groups)
    # rows: G group sums (=weight), 1 area (= 680-54), NZ coverage rows (>= -[x in B]); columns: t then (g, b)
    repcov = COV[rb].toarray().ravel()
    NR = G + 1 + NZ
    lo = np.r_[[g[2] for g in groups], 680 - 54, -repcov]
    hi = np.r_[[g[2] for g in groups], 680 - 54, np.full(NZ, highspy.kHighsInf)]
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('primal_feasibility_tolerance', 1e-10); h.setOptionValue('dual_feasibility_tolerance', 1e-10)
    h.changeObjectiveSense(highspy.ObjSense.kMaximize)
    h.addRows(NR, lo, hi, 0, np.zeros(NR, dtype=np.int32), np.array([], dtype=np.int32), np.array([]))
    INF = highspy.kHighsInf
    # t: coefficient -1 on every coverage row, bounded in [-50, 50] (any feasible t is within [0, 14])
    h.addCol(1.0, -50, 50, NZ, np.arange(G + 1, NR, dtype=np.int32), -np.ones(NZ))
    cols = [(-1, -1)]
    # artificials on the equalities (cost -1e4) so the master is always feasible
    for r in range(G + 1):
        for v in (1.0, -1.0):
            h.addCol(-1e4, 0, INF, 1, np.array([r], dtype=np.int32), np.array([v])); cols.append((-2, r))
    inpool = [np.zeros(NB, bool) for _ in groups]

    def colvec(g, b):
        cv = COV[b]
        rows = np.r_[g, G, G + 1 + cv.indices].astype(np.int32)
        vals = np.r_[1.0, float(area[b]), cv.data]
        return rows, vals

    def add(g, bs):
        for b in bs:
            if inpool[g][b]: continue
            rows, vals = colvec(g, b)
            h.addCol(0.0, 0, INF, len(rows), rows, vals); cols.append((g, int(b))); inpool[g][b] = True

    for g, (name, mask, wgt) in enumerate(groups):   # initial pool: largest eligible boxes
        idx = np.where(mask)[0]
        add(g, idx[np.argsort(-area[idx])][:400])
    while True:
        h.run()
        y = np.array(h.getSolution().row_dual)
        base = COV @ y[G + 1:] + y[G] * area     # y . (area, coverage) part per box
        added = 0
        for g, (name, mask, wgt) in enumerate(groups):
            red = -(y[g] + base)                 # reduced cost of (g, b) in a max problem: want <= 0
            red[~mask] = -1; red[inpool[g]] = -1
            cand = np.where(red > 1e-9)[0]
            if len(cand):
                add(g, cand[np.argsort(-red[cand])][:300]); added += 1
        if not added: break
    tf = h.getInfo().objective_function_value
    # ---- exact certificate
    basis = h.getBasis(); B = highspy.HighsBasisStatus.kBasic
    bcols = [k for k, st in enumerate(basis.col_status) if st == B]
    nbrows = [r for r, st in enumerate(basis.row_status) if st != B]
    sol = h.getSolution()
    if any(cols[k][0] == -2 and abs(sol.col_value[k]) > 1e-12 for k in bcols):
        return {'status': 'artificial', 't_float': tf}
    bcols = [k for k in bcols if cols[k][0] != -2]
    if len(bcols) != len(nbrows):
        return {'status': 'nonsquare %d x %d' % (len(nbrows), len(bcols)), 't_float': tf}

    def entry(r, k):
        g, b = cols[k]
        if g == -1: return -1 if r > G else 0
        if r < G: return int(r == g)
        if r == G: return int(area[b])
        return int(COV[b, r - G - 1])
    Mt = flint.fmpq_mat([[entry(r, k) for k in bcols] for r in nbrows])
    rhs = flint.fmpq_mat([[int(lo[r])] for r in nbrows])
    xv = Mt.solve(rhs); xs = [Fr(int(xv[i, 0].p), int(xv[i, 0].q)) for i in range(len(bcols))]
    cost = [1 if cols[k][0] == -1 else 0 for k in bcols]
    yt = Mt.transpose().solve(flint.fmpq_mat([[c] for c in cost]))
    yy = [Fr(0)] * NR
    for i, r in enumerate(nbrows): yy[r] = Fr(int(yt[i, 0].p), int(yt[i, 0].q))
    # primal checks
    tval = Fr(0); act = [Fr(0)] * NR
    for i, k in enumerate(bcols):
        g, b = cols[k]
        if g == -1:
            tval = xs[i]; assert -50 < tval < 50
            for r in range(G + 1, NR): act[r] -= tval
        else:
            assert xs[i] >= 0
            act[g] += xs[i]; act[G] += xs[i] * int(area[b])
            for zz in COV[b].indices: act[G + 1 + zz] += xs[i]
    if not any(cols[k][0] == -1 for k in bcols):
        return {'status': 't nonbasic', 't_float': tf}
    for r in range(G + 1): assert act[r] == int(lo[r]), ('eq', r)
    for r in range(G + 1, NR): assert act[r] >= int(lo[r]), ('cov', r)
    # dual checks: y <= 0 on >= rows, t column: 1 - sum_cov(-y) ... = 1 + sum y_cov = 0 (t basic, free in range)
    assert all(yy[r] <= 0 for r in range(G + 1, NR))
    assert 1 + sum(yy[G + 1:]) == 0
    yf = np.array([float(v) for v in yy])
    base = COV @ yf[G + 1:] + yf[G] * area
    near = 0
    for g, (name, mask, wgt) in enumerate(groups):
        red = -(yf[g] + base); red[~mask] = -np.inf
        mag = 1 + np.abs(yf[g]) + np.abs(yf[G]) * area + (np.abs(COV) @ np.abs(yf[G + 1:]))
        for b in np.where(red > -1e-9 * mag)[0]:
            near += 1
            rb_ = -(yy[g] + yy[G] * int(area[b]) + sum(yy[G + 1 + zz] for zz in COV[b].indices))
            assert rb_ <= 0, ('dual', g, b)
    dual = sum(yy[r] * int(lo[r]) for r in range(NR))
    assert dual == tval, ('gap', dual, tval)
    W = [[cols[k][0], cols[k][1], str(xs[i])] for i, k in enumerate(bcols) if cols[k][0] >= 0 and xs[i] != 0]
    return {'status': 'ok', 't_exact': str(tval), 't_float': float(tval), 'feasible': tval >= 1,
            'weights': W, 'duals': {int(r): str(yy[r]) for r in range(NR) if yy[r] != 0}, 'near_checked': near}


def cases(rb):
    S = BOX[rb][0]
    e0 = bool(ELIG0[rb])
    out = [('free', 'free'), ('free', 'one'), ('one', 'free')]
    if e0: out += [('zero', 'free'), ('zero', 'one')]
    return out


def groups_for(case, a):
    r, m = case
    mixmask = (area == a) & (ELIG1 if m == 'one' else True)
    gs = []
    if r != 'zero': gs.append(('slot0', ELIG0, 1))
    if r != 'one' and m != 'one': gs.append(('slot1', ELIG1, 1))
    gs.append(('mix%d' % a, mixmask, 1))
    k = 14 - 1 - len(gs)
    gs.append(('free', np.ones(NB, bool), k))
    return gs


if __name__ == '__main__':
    r0, r1, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    fo = open(out, 'a')
    for ri in range(r0, r1):
        rb = rep_box(REPS[ri])
        for case in cases(rb):
            t = time.time()
            gs = groups_for(case, 40)
            try:
                res = solve_case(rb, gs, None)
            except AssertionError as e:
                res = {'status': 'assert %r' % (e.args,)}
            rec = {'rep': ri, 'rows': REPS[ri], 'box': int(rb), 'area': 40, 'case': case,
                   'groups': [(g[0], int(g[2])) for g in gs], 'sec': round(time.time() - t, 1), **res}
            fo.write(json.dumps(rec) + '\n'); fo.flush()
            print(ri, case, res.get('status'), res.get('t_float'), res.get('feasible'), rec['sec'], flush=True)

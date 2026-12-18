"""og-45242a1d9bc1: for each opening and integer s in 63..122, maximise
      V(w) = 75400 * sum_x U(x,s) E(x) - (2750 + 7 s)^2
over feasible weightings at excess s, using the exact U table of og-1353100f1dde (expanded from orbit
representatives by the opening stabiliser). Exact optimum via the same certificate as lp.py.
Usage: python lp2.py OPENING table_dir OUT.jsonl
"""
import sys, os, json, glob, numpy as np
o = int(sys.argv[1]); tdir = sys.argv[2]; out = sys.argv[3]
SLIST = list(range(int(sys.argv[4]), int(sys.argv[5]) - 1, -1)) if len(sys.argv) > 5 else list(range(63, 123))   # optional: from high to low
sys.argv = ['lp.py', str(o), '0', '0', 'unused']
import lp
from fractions import Fraction as Fr

info = lp.info; OP = info['openings'][o]; NC = lp.NC
U = {}
for f in glob.glob(tdir + '/o%d_*.jsonl' % o):
    for line in open(f):
        r = json.loads(line)
        assert r['exact'] is not None
        U[(r['x0'], r['s'])] = r['U']
orb = OP['orbit_of']
fo = open(out, 'a'); ms = None
init = list(np.where(lp.area >= 50)[0])
for s in SLIST:
    if os.path.exists('stage2/cert_o%d_s%d.json' % (o, s)): continue   # another worker did it
    Ux = np.array([U[(orb[x], s)] for x in range(NC)])
    cost = lp.Ac @ Ux                       # sum of U over the cells of each box (integers)
    const = int(sum(Ux * (lp.inO_cell - 1)))  # sum_x U_x ([x in O] - 1)
    if ms is None: ms = lp.Master(init, s)
    ms.set_s(s); ms.set_obj(cost)
    ms.solve(cost)
    # exact_certificate adds inO_cell[x0]-1 for cell x0; pick x0 with inO=1 so that term is 0
    x0 = OP['cells'][0]
    val, cert = lp.exact_certificate(ms, cost, s, x0)
    S = val + const                          # exact max of sum_x U(x,s) E(x)
    # explicit certificate: exact basis weights (the witness / optimal weighting) and exact duals
    import flint
    bx, tr = cert['basis_boxes'], cert['tight_rows']
    lo, hi = lp.row_bounds(s)
    sub = lp.A[:, bx].toarray()
    Mt = flint.fmpq_mat([[int(v) for v in sub[r]] for r in tr])
    wq = Mt.solve(flint.fmpq_mat([[int(lo[r])] for r in tr]))
    yq = Mt.transpose().solve(flint.fmpq_mat([[int(cost[b])] for b in bx]))
    W8 = {int(b): str(Fr(int(wq[k, 0].p), int(wq[k, 0].q))) for k, b in enumerate(bx) if wq[k, 0] != 0}
    Y = {int(r): str(Fr(int(yq[k, 0].p), int(yq[k, 0].q))) for k, r in enumerate(tr) if yq[k, 0] != 0}
    json.dump({'o': o, 's': s, 'weights_by_box': W8, 'duals_by_row': Y,
               'rows': 'row 0: sum w = 12; row 1: sum area*w = s+526; rows 2..581: cover of cell k-2; rows 582..606: row floor of row k-582'},
              open('stage2/cert_o%d_s%d.json' % (o, s), 'w'))
    V = 75400 * S - (2750 + 7 * s) ** 2
    rec = {'o': o, 's': s, 'max_sumUE': str(S), 'max_sumUE_float': float(S), 'V': str(V), 'V_float': float(V),
           'sign': 'witness (V>=0)' if V >= 0 else 'excluded (V<0)', 'cert': cert,
           'U_hist': {int(k): int(v) for k, v in zip(*np.unique(Ux, return_counts=True))}}
    fo.write(json.dumps(rec) + '\n'); fo.flush()
    print(o, s, float(S), float(V), rec['sign'], rec['U_hist'], flush=True)

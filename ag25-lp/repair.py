"""Redo the (opening, cell, s) records whose final basis kept an artificial (degenerate): after column generation,
fix every artificial column to zero (upper bound 0) and re-solve so the basis is purely structural, then certify
exactly as in lp.py.  Usage: python repair.py OPENING in_dir out.jsonl"""
import sys, json, glob, time, numpy as np
o = int(sys.argv[1]); idir = sys.argv[2]; out = sys.argv[3]
sys.argv = ['lp.py', str(o), '0', '0', 'unused']
import lp
bad = []
for f in glob.glob(idir + '/o%d_*.jsonl' % o):
    for line in open(f):
        r = json.loads(line)
        if r['exact'] is None: bad.append((r['x0'], r['s']))
print(len(bad), 'to repair', flush=True)
fo = open(out, 'a')
init = list(np.where(lp.area >= 50)[0])
for (x0, s) in bad:
    t = time.time()
    cost = lp.Ac[:, x0].toarray().ravel()
    ms = lp.Master(init, s); ms.set_obj(cost); ms.solve(cost)
    arts = [k for k, b in enumerate(ms.cols) if b < 0]
    for k in arts: ms.h.changeColBounds(k, 0, 0)
    ms.solve(cost)
    err = ''
    for attempt in range(3):
        try:
            val, cert = lp.exact_certificate(ms, cost, s, x0); break
        except Exception as e:
            err = str(e); val = None
            # nudge: re-run from scratch with a different simplex strategy
            ms.h.setOptionValue('simplex_strategy', [4, 1, 2][attempt]); ms.h.clearSolver(); ms.solve(cost)
    rec = {'o': o, 'x0': x0, 'cell': lp.info['cells'][x0], 's': s,
           'float': ms.h.getInfo().objective_function_value + lp.inO_cell[x0] - 1,
           'exact': str(val) if val is not None else None, 'U': (val.numerator // val.denominator) if val is not None else None,
           'err': '' if val is not None else err, 'pool': len(ms.cols), 'sec': round(time.time() - t, 2),
           'cert': cert if val is not None else None}
    fo.write(json.dumps(rec) + '\n'); fo.flush(); print(x0, s, rec['exact'] is not None, err, flush=True)

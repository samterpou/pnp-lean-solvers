"""per class (X0, Y-pattern) LP: min w(X0) + tY + tXp + tYp + 5 tN + 3 tA, sum_H w = 1, w >= 0, t_F >= w(B) for B in F.
Value < 1  =>  every plan in the class leaves H uncovered (integer certificate checked by cert9.py).
Usage: python lp9.py OUT.jsonl [xi ...]"""
import sys, json, itertools, numpy as np, highspy
from base9 import *
def families(x0):
    pat = []
    miss3 = J3 & ~CM[x0]
    Xp = P3[[(CM[k] & miss3) == miss3 and k != x0 for k in P3]]
    for comb in itertools.combinations([3, 8, 13, 23, 25], 3):
        pm = bit(comb); miss20 = J20 & ~pm
        Yc = Yi[[(CM[k] & J20) == pm for k in Yi]]
        if len(Yc) == 0: continue
        Yp = P20[[(CM[k] & miss20) == miss20 for k in P20]]
        pat.append((comb, Yc, Yp))
    return Xp, pat
def solve(x0, Yc, Xp, Yp, tol=1e-9):
    fams = [('Y', Yc, 1), ('Xp', Xp, 1), ('Yp', Yp, 1), ('N', NEU, 5), ('A', np.arange(len(BOX)), 3)]
    nH = len(H); nv = nH + len(fams)
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    INF = highspy.kHighsInf
    for v in range(nH): h.addVar(0, INF)
    for f in fams: h.addVar(0, INF)
    cost = np.zeros(nv); cost[KH[x0].indices] = 1
    for t, f in enumerate(fams): cost[nH + t] = f[2]
    h.changeColsCost(nv, np.arange(nv, dtype=np.int32), cost)
    h.addRow(1, 1, nH, np.arange(nH, dtype=np.int32), np.ones(nH))
    w = np.full(nH, 1.0 / nH)
    added = [set() for _ in fams]
    while True:
        new = 0
        for t, (nm, idx, mult) in enumerate(fams):
            sc = KH[idx] @ w
            tv = h.getSolution().col_value[nH + t] if h.getNumRow() > 1 else -1
            order = np.argsort(-sc)[:40]
            for o in order:
                if sc[o] <= tv + tol: break
                k = int(idx[o])
                if k in added[t]: continue
                r = KH[k]; added[t].add(k); new += 1
                h.addRow(-INF, 0, len(r.indices) + 1, np.r_[r.indices, nH + t].astype(np.int32), np.r_[r.data, -1.0])
        if new == 0: break
        h.run(); w = np.array(h.getSolution().col_value[:nH])
    return h.getInfo().objective_function_value, w
if __name__ == '__main__':
    out = open(sys.argv[1], 'a'); xs = [int(a) for a in sys.argv[2:]] or list(range(len(Xi)))
    for xi in xs:
        x0 = int(Xi[xi]); Xp, pats = families(x0)
        for comb, Yc, Yp in pats:
            v, w = solve(x0, Yc, Xp, Yp)
            out.write(json.dumps({'xi': xi, 'x0': x0, 'pattern': comb, 'nY': len(Yc), 'nXp': len(Xp), 'nYp': len(Yp),
                                  'value': v, 'w': [float(a) for a in w]}) + '\n'); out.flush()
            print(xi, comb, len(Yc), len(Xp), len(Yp), 'LP', round(v, 5), flush=True)

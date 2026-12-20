"""ag25-bb: generic certified LP engine for AG(2,5) cover rows (og AG25 family).

A problem spec (JSON) describes: fixed boxes, the zero cells that must be covered, row/column degree needs, and the
free slots still to choose, each slot ranging over a family of closed boxes ("contains" a cell, an exact "shape",
or anything), with a multiplicity. For ANY integer weights Y >= 0 on (required uncovered cells, rows, cols):
    need . Y  <=  sum over slots of mult * max over the slot's family of s(B),
    s(B) = Y(required uncovered cells of B) + Y(rows of B) + Y(cols of B)
because every solution covers each required cell and meets every degree need. If need.Y exceeds the right side,
the spec has no solution. Modes:
  python engine.py lp SPEC                 pooled bound; writes a certificate if it is < 1
  python engine.py cover1 SPEC SLOT        branch on slot SLOT (mult 1): cover every candidate box B of that slot by
                                           1-D threshold certificates (each refutes all B with s(B) < thr); candidates
                                           no certificate reaches are listed as hard (branch deeper on them)
Spec keys: "table" (25 ints, optional; default the og AG25 table), "fixed": [[rows...] or [[rows],[cols]]],
  "cells": "all" | [[i,j],...] | {"rows":[..], "cols":[..]} (cells in those rows OR columns), "row_need": 3, "col_need": 3,
  "slots": [{"name":..,"mult":1,"contains":[i,j],"shape":[r,c],"rows_in":[..],"cols_in":[..]} ...].
Certificates: JSONL lines {"mode","slot","Y","thr"}; verify with check.py (independent code)."""
import sys, json, numpy as np, scipy.sparse as sp, highspy
AG25 = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
SCALE = 10 ** 6
class Problem:
    def __init__(self, spec):
        self.M = spec.get('table', AG25); M = self.M
        self.z = lambda i, j: (M[i] >> j) & 1 == 0
        ZR = [sum(1 << i for i in range(25) if self.z(i, j)) for j in range(30)]
        FULL = (1 << 25) - 1; seen = {FULL}; fr = [FULL]
        while fr: fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
        cols = lambda S: [j for j in range(30) if S & ZR[j] == S]
        self.BOX = [(frozenset(i for i in range(25) if s >> i & 1), frozenset(cols(s))) for s in sorted(seen) if s and cols(s)]
        self.nb = len(self.BOX)
        def mkbox(f):
            if f and isinstance(f[0], list): return (frozenset(f[0]), frozenset(f[1]))
            s = sum(1 << i for i in f); return (frozenset(i for i in range(25) if s >> i & 1), frozenset(cols(s)))
        self.fixed = [mkbox(f) for f in spec.get('fixed', [])]
        inb = lambda B, c: c[0] in B[0] and c[1] in B[1]
        Z = [(i, j) for i in range(25) for j in range(30) if self.z(i, j)]
        cs = spec.get('cells', 'all')
        if cs == 'all': req = Z
        elif isinstance(cs, dict): req = [c for c in Z if c[0] in cs.get('rows', []) or c[1] in cs.get('cols', [])]
        else: req = [tuple(c) for c in cs]
        self.cells = [c for c in req if not any(inb(F, c) for F in self.fixed)]
        rn, cn = spec.get('row_need', 3), spec.get('col_need', 3)
        nC = len(self.cells); cid = {c: t for t, c in enumerate(self.cells)}
        self.need = np.array([1] * nC + [max(0, rn - sum(i in F[0] for F in self.fixed)) for i in range(25)] +
                             [max(0, cn - sum(j in F[1] for F in self.fixed)) for j in range(30)], float)
        I, J = [], []
        for k, (rs, cs_) in enumerate(self.BOX):
            for i in rs:
                for j in cs_:
                    t = cid.get((i, j))
                    if t is not None: I.append(k); J.append(t)
                I.append(k); J.append(nC + i)
            for j in cs_: I.append(k); J.append(nC + 25 + j)
        self.K = sp.csr_matrix((np.ones(len(I)), (I, J)), shape=(self.nb, nC + 55))
        if 'area_budget' in spec:   # total area of the SLOT boxes <= A: extra dual variable lam >= 0, column -area(B), need -A
            area = np.array([len(r) * len(c) for r, c in self.BOX], float)
            self.K = sp.hstack([self.K, sp.csr_matrix(-area.reshape(-1, 1))]).tocsr()
            self.need = np.append(self.need.astype(float), -float(spec['area_budget']))
        self.slots = []
        for s in spec['slots']:
            fam = np.array([k for k, B in enumerate(self.BOX)
                            if ('contains' not in s or inb(B, s['contains'])) and ('shape' not in s or (len(B[0]), len(B[1])) == tuple(s['shape']))
                            and set(s.get('rows_in', [])) <= B[0] and set(s.get('cols_in', [])) <= B[1]])
            self.slots.append((s.get('name', str(len(self.slots))), fam, s.get('mult', 1)))
    def dual(self, blocks):
        """min sum mult*t_b s.t. need.Y = 1, t_b >= s(B) for B in block b, Y >= 0 (row generation). Returns (value, Y)."""
        K, need = self.K, self.need; nY = K.shape[1]; INF = highspy.kHighsInf; nbk = len(blocks)
        h = highspy.Highs(); h.setOptionValue('output_flag', False)
        for v in range(nY): h.addVar(0, INF if not (v == nY - 1 and need[-1] < 0) else 0.05)   # cap lam (check it is not at the cap)
        for t in range(nbk): h.addVar(-INF, INF)
        cost = np.zeros(nY + nbk); cost[nY:] = [m for _, m in blocks]
        h.changeColsCost(len(cost), np.arange(len(cost), dtype=np.int32), cost)
        nz = np.where(need != 0)[0]; h.addRow(1, 1, len(nz), nz.astype(np.int32), need[nz])
        Yv = np.maximum(need, 0) / np.maximum(need, 0).sum(); added = [set() for _ in blocks]; first = True
        while True:
            new = 0; sc = K @ Yv
            for t, (idx, m) in enumerate(blocks):
                s = sc[idx]; uv = -1e18 if first else h.getSolution().col_value[nY + t]
                for o in np.argsort(-s)[:60]:
                    if s[o] <= uv + 1e-9: break
                    k = int(idx[o])
                    if k in added[t]: continue
                    added[t].add(k); new += 1; r = K[k]
                    h.addRow(-INF, 0, len(r.indices) + 1, np.append(r.indices, nY + t).astype(np.int32), np.append(r.data, -1.0))
            if new == 0: break
            first = False; h.run(); Yv = np.array(h.getSolution().col_value[:nY])
        self.status = h.modelStatusToString(h.getModelStatus())
        return h.getInfo().objective_function_value, Yv
    def integer(self, Yv):
        Y = np.maximum(0, np.floor(Yv * SCALE)).astype(np.int64)
        if self.need[-1] < 0: Y[-1] = int(np.ceil(Yv[-1] * SCALE))   # round lam UP: only lowers every score and need.Y consistently
        return Y, self.K.astype(np.int64) @ Y, int((self.need.astype(np.int64) * Y).sum())
def main():
    mode, spec = sys.argv[1], json.load(open(sys.argv[2])); P = Problem(spec)
    print('closed boxes', P.nb, 'required cells', len(P.cells), 'slots', [(n, len(f), m) for n, f, m in P.slots], flush=True)
    out = sys.argv[2].rsplit('.', 1)[0] + '_' + mode + '.jsonl'
    if mode == 'lp':
        v, Yv = P.dual([(f, m) for _, f, m in P.slots]); Y, sc, lhs = P.integer(Yv)
        bound = sum(m * int(sc[f].max()) for _, f, m in P.slots)
        print('status', getattr(P, 'status', '?'), 'lam', float(Yv[-1]) if 'area_budget' in spec else None); print('LP bound', round(v, 6), 'integer lhs', lhs, 'rhs', bound, 'CERTIFIED: NO SOLUTION' if lhs > bound else 'no certificate (bound >= 1)')
        if lhs > bound: json.dump({'mode': 'lp', 'Y': Y.tolist(), 'thr': lhs - bound}, open(out, 'w'))
    elif mode == 'cover1':
        t = int(sys.argv[3]); name, fam, mult = P.slots[t]; assert mult == 1
        others = [(f, m) for u, (_, f, m) in enumerate(P.slots) if u != t]
        left = np.ones(len(fam), bool); hard = []; n = 0
        with open(out, 'w') as fo:
            while left.any():
                pos = int(np.where(left)[0][0]); k = int(fam[pos])
                v, Yv = P.dual([(np.array([k]), 1)] + others); Y, sc, lhs = P.integer(Yv)
                thr = lhs - sum(m * int(sc[f].max()) for f, m in others)
                hit = sc[fam] < thr
                if hit[pos]: fo.write(json.dumps({'mode': 'cover1', 'slot': t, 'lp': v, 'Y': Y.tolist(), 'thr': thr}) + '\n'); n += 1
                else: hard.append(k); hit[pos] = True
                left &= ~hit
                if n % 25 == 0: print(n, 'certs, candidates left', int(left.sum()), 'hard', len(hard), flush=True)
        print('slot', name, 'candidates', len(fam), 'certificates', n, 'hard', len(hard), 'ALL REFUTED' if not hard else 'HARD LEFT: ' + str(hard[:20]))
if __name__ == '__main__': main()

"""Independent checker for ag25-bb certificates (written separately from engine.py; shares no code with it).
python check.py SPEC CERTS.jsonl   -> verifies every certificate in integer arithmetic and the claimed coverage:
  mode lp:      need.Y > sum_slots mult * max s           => the spec has no solution
  mode cover1:  slot t's candidates B with s(B) < need.Y - sum_{other slots} mult*max s are refuted;
                the union over certificates must be all candidates of slot t => no solution."""
import sys, json, numpy as np, scipy.sparse as sp
AG25 = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
spec = json.load(open(sys.argv[1])); M = spec.get('table', AG25)
free = lambda i, j: not (M[i] >> j) & 1
rowfree = [frozenset(j for j in range(30) if free(i, j)) for i in range(25)]
colsets = {frozenset(range(30))}; todo = list(colsets)
while todo:
    nxt = []
    for C in todo:
        for rf in rowfree:
            D = C & rf
            if D not in colsets: colsets.add(D); nxt.append(D)
    todo = nxt
R = lambda C: frozenset(i for i in range(25) if C <= rowfree[i])
Cof = lambda S: frozenset(j for j in range(30) if all(free(i, j) for i in S))
boxes = sorted([(R(C), C) for C in colsets if C and R(C)], key=lambda b: sum(1 << i for i in b[0]))
print('closed boxes', len(boxes))
def fixbox(f):
    if f and isinstance(f[0], list):
        b = (frozenset(f[0]), frozenset(f[1])); assert b[1] == Cof(b[0]) and b[0] == R(b[1]), 'fixed box not closed'; return b
    C = Cof(f); return (R(C), C)
fixed = [fixbox(f) for f in spec.get('fixed', [])]
inside = lambda b, c: c[0] in b[0] and c[1] in b[1]
zeros = [(i, j) for i in range(25) for j in range(30) if free(i, j)]
cs = spec.get('cells', 'all')
req = zeros if cs == 'all' else ([c for c in zeros if c[0] in cs.get('rows', []) or c[1] in cs.get('cols', [])] if isinstance(cs, dict) else [tuple(c) for c in cs])
cells = [c for c in req if not any(inside(F, c) for F in fixed)]; cid = {c: t for t, c in enumerate(cells)}; nC = len(cells)
rn, cn = spec.get('row_need', 3), spec.get('col_need', 3)
need = np.array([1] * nC + [max(0, rn - sum(i in F[0] for F in fixed)) for i in range(25)] + [max(0, cn - sum(j in F[1] for F in fixed)) for j in range(30)], dtype=np.int64)
rr, cc = [], []
for k, (rs, cs_) in enumerate(boxes):
    for i in rs:
        for j in cs_:
            if (i, j) in cid: rr.append(k); cc.append(cid[(i, j)])
        rr.append(k); cc.append(nC + i)
    for j in cs_: rr.append(k); cc.append(nC + 25 + j)
K = sp.csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(len(boxes), nC + 55))
fams = []
for s in spec['slots']:
    f = [k for k, b in enumerate(boxes) if ('contains' not in s or inside(b, s['contains'])) and
         ('shape' not in s or (len(b[0]), len(b[1])) == tuple(s['shape'])) and set(s.get('rows_in', [])) <= b[0] and set(s.get('cols_in', [])) <= b[1]]
    fams.append((np.array(f), s.get('mult', 1)))
covered = {}; ok_lp = False; n = 0
for line in open(sys.argv[2]):
    c = json.loads(line); Y = np.array(c['Y'], dtype=np.int64); assert len(Y) == nC + 55 and (Y >= 0).all(); n += 1
    sc = K @ Y; lhs = int((need * Y).sum())
    if c['mode'] == 'lp':
        ok_lp |= lhs > sum(m * int(sc[f].max()) for f, m in fams)
    else:
        t = c['slot']; thr = lhs - sum(m * int(sc[f].max()) for u, (f, m) in enumerate(fams) if u != t)
        assert fams[t][1] == 1
        covered.setdefault(t, set()).update(int(k) for k in fams[t][0][sc[fams[t][0]] < thr])
print('certificates', n)
if ok_lp: print('LP CERTIFICATE VALID: NO SOLUTION')
for t, S in covered.items():
    tot = len(fams[t][0]); print('slot', t, 'refuted', len(S), 'of', tot)
    if len(S) == tot: print('ALL CANDIDATES OF SLOT %d REFUTED: NO SOLUTION' % t)

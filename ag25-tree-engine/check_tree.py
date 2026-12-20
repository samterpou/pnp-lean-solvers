"""Independent checker for the full og-c841bc0b6125 certificate tree (shares no code with the engine).
Claim (see check_pairs.py): no ten closed zero boxes complete a, b, R0, T as required. Proof structure checked here:
 depth 2: every certificate Y (certs.jsonl, certs2.jsonl) refutes all (mark-0 box B0, mark-1 box B1) with
          s(B0) + s(B1) < need.Y - max_{mark2} s - max_{mark3} s - max_{mark4} s - 5 max s;
 depth 3: for a pair (B0, B1) left over (listed by CONTENT in tree_hard.jsonl), certificates in tree_d3.jsonl refute every
          mark-2 box B2 with s(B2) < need.Y - s(B0) - s(B1) - max_{mark3} s - max_{mark4} s - 5 max s.
Passes iff every pair is refuted at depth 2 or is a listed hard pair whose mark-2 boxes are all refuted at depth 3.
Usage: python -I check_tree.py   (run in work/v2/c841)"""
import sys, json, numpy as np, scipy.sparse as sp
M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
fr = lambda i, j: not (M[i] >> j) & 1
rowC = [frozenset(j for j in range(30) if fr(i, j)) for i in range(25)]
Cs = {frozenset(range(30))}; frontier = list(Cs)
while frontier:
    nxt = []
    for C in frontier:
        for rc in rowC:
            D = C & rc
            if D not in Cs: Cs.add(D); nxt.append(D)
    frontier = nxt
rowsof = lambda C: frozenset(i for i in range(25) if all(fr(i, j) for j in C))
colsof = lambda S: frozenset(j for j in range(30) if all(fr(i, j) for i in S))
closed = sorted([(rowsof(C), C) for C in Cs if C and rowsof(C)], key=lambda bx: sum(1 << i for i in bx[0]))
print('closed boxes', len(closed), flush=True)
bx = lambda S: (rowsof(colsof(S)), colsof(S))
A = (frozenset([0,1,5,6,13,23]), colsof([0,1,5,6,13,23])); B = bx([5,8,13,20]); R0 = bx([2,5,8,13]); T = bx([2,5,16])
assert T[0] == frozenset([2,5,16]) and sum(1 << i for i in B[0]) == 1057056
fixed = [A, B, R0, T]
inb = lambda b, c: c[0] in b[0] and c[1] in b[1]
cells = [(i, j) for i in range(25) for j in range(30) if fr(i, j) and (i in (2,5,16) or j in T[1]) and not any(inb(F, (i, j)) for F in fixed)]
cid = {c: t for t, c in enumerate(cells)}; nC = len(cells)
need = np.array([1] * nC + [max(0, 3 - sum(i in F[0] for F in fixed)) for i in range(25)] + [max(0, 3 - sum(j in F[1] for F in fixed)) for j in range(30)], dtype=np.int64)
rr, cc = [], []
for k, (rs, cs) in enumerate(closed):
    for i in rs:
        for j in cs:
            t = cid.get((i, j))
            if t is not None: rr.append(k); cc.append(t)
        rr.append(k); cc.append(nC + i)
    for j in cs: rr.append(k); cc.append(nC + 25 + j)
K = sp.csr_matrix((np.ones(len(rr), dtype=np.int64), (rr, cc)), shape=(len(closed), nC + 55))
MARKS = [(11,7),(12,12),(14,24),(17,27),(20,9)]
MB = [np.array([k for k, b in enumerate(closed) if inb(b, c)]) for c in MARKS]
n0, n1 = len(MB[0]), len(MB[1])

import time
from numba import njit
@njit(cache=True)
def mark(cov, rows, L, o):                 # set bit (r, o[i]) for i < L[r]: the pairs this certificate refutes
    for r in rows:
        for i in range(L[r]):
            c = o[i]; cov[r, c >> 3] |= np.uint8(128 >> (c & 7))
t0 = time.time()
def scores(Y):
    Y = np.array(Y, dtype=np.int64); assert len(Y) == nC + 55 and (Y >= 0).all()
    return Y, K @ Y
import subprocess, os
NSH = int(os.environ.get('CHECK_SHARDS', '4'))   # parallel shards (result does not depend on it)
if len(sys.argv) > 2 and sys.argv[1] == '--shard':        # worker: certificates with index % NSH == shard
    sh = int(sys.argv[2]); cov = np.zeros((n0, (n1 + 7) // 8), np.uint8); ncert = 0; idx = -1
    def flush(batch):                     # scores for 64 certificates in one sparse product (same integers as K @ Y each)
        global ncert
        Ys = [np.array(y, dtype=np.int64) for y in batch]
        for y in Ys: assert len(y) == nC + 55 and (y >= 0).all()
        SC = K @ np.stack(Ys, axis=1)
        for c, Y in enumerate(Ys):
            sc = SC[:, c]
            thr = int((need * Y).sum()) - sum(int(sc[MB[t]].max()) for t in (2, 3, 4)) - 5 * int(sc.max())
            s0 = sc[MB[0]]; s1 = sc[MB[1]]
            o = np.argsort(s1, kind='stable'); s1s = s1[o]
            L = np.searchsorted(s1s, thr - s0, side='left')
            rows = np.nonzero(L)[0]
            if len(rows): mark(cov, rows, L, o)
            ncert += 1
    batch = []
    for fn in ('certs.jsonl', 'certs2.jsonl'):
        for line in open(fn):
            idx += 1
            if idx % NSH != sh: continue
            batch.append(json.loads(line)['Y'])
            if len(batch) == 64: flush(batch); batch = []
    if batch: flush(batch)
    np.save('cov_shard%d.npy' % sh, cov); print('shard', sh, 'certs', ncert, '%.0fs' % (time.time() - t0), flush=True)
    raise SystemExit(0)
procs = [subprocess.Popen([sys.executable, '-I', os.path.abspath(__file__), '--shard', str(i)], env=dict(os.environ, CHECK_SHARDS=str(NSH))) for i in range(NSH)]
assert all(p.wait() == 0 for p in procs), 'a shard failed'
cov = np.load('cov_shard0.npy')
for i in range(1, NSH): cov |= np.load('cov_shard%d.npy' % i)
ncert = sum(1 for fn in ('certs.jsonl', 'certs2.jsonl') for _ in open(fn))
bits = np.unpackbits(cov, axis=1)[:, :n1]
left = np.argwhere(bits == 0)
print('depth-2 certificates', ncert, 'pairs', n0 * n1, 'not refuted at depth 2', len(left))
if len(left) > 100000:
    print('INCOMPLETE (expected while the run is in progress): too many left-over pairs to match'); raise SystemExit(1)
key = lambda k: (sum(1 << i for i in closed[k][0]), sum(1 << j for j in closed[k][1]))
hard = {(tuple(h['b0']), tuple(h['b1'])) for h in map(json.loads, open('tree_hard.jsonl'))}
left_named = {(key(int(MB[0][r])), key(int(MB[1][c]))) for r, c in left}
missing = left_named - hard
print('left-over pairs', len(left_named), 'listed as hard', len(left_named & hard), 'NOT listed', len(missing))
pos = {key(k): k for k in range(len(closed))}
d3 = {}
for c in map(json.loads, open('tree_d3.jsonl')): d3.setdefault((tuple(c['b0']), tuple(c['b1'])), []).append(c['Y'])
bad = []
for pair in left_named & hard:
    k0, k1 = pos[pair[0]], pos[pair[1]]
    assert k0 in set(MB[0].tolist()) and k1 in set(MB[1].tolist())
    hit = np.zeros(len(MB[2]), bool)
    Ys = [np.array(Yl, dtype=np.int64) for Yl in d3.get(pair, [])]
    for y in Ys: assert len(y) == nC + 55 and (y >= 0).all()
    SC = K @ np.stack(Ys, axis=1) if Ys else np.zeros((len(closed), 0), np.int64)   # one product per pair (same integers)
    for c, Y in enumerate(Ys):
        sc = SC[:, c]
        thr = int((need * Y).sum()) - int(sc[k0]) - int(sc[k1]) - int(sc[MB[3]].max()) - int(sc[MB[4]].max()) - 5 * int(sc.max())
        hit |= sc[MB[2]] < thr
    if not hit.all(): bad.append((pair, int((~hit).sum())))
print('hard pairs checked at depth 3', len(left_named & hard), 'incomplete', len(bad), '%.0fs' % (time.time() - t0))
ok = len(missing) == 0 and not bad
print('ALL CASES REFUTED: NO SOLUTION' if ok else 'INCOMPLETE (expected while the run is in progress)')

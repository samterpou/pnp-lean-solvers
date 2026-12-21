"""Independent checker for the full og-c841bc0b6125 certificate tree (shares no code with the engine).
Claim (see check_pairs.py): no ten closed zero boxes complete a, b, R0, T as required. Proof structure checked here:
 depth 2: every certificate Y (certs.jsonl, certs2.jsonl) refutes all (mark-0 box B0, mark-1 box B1) with
          s(B0) + s(B1) < need.Y - max_{mark2} s - max_{mark3} s - max_{mark4} s - 5 max s;
 depth 3: for a pair (B0, B1) left over (listed by CONTENT in tree_hard.jsonl), certificates in tree_d3.jsonl refute every
          mark-2 box B2 with s(B2) < need.Y - s(B0) - s(B1) - max_{mark3} s - max_{mark4} s - 5 max s.
swap rule: if mark-t boxes B, B2 have act(B) ⊇ act(B2) (act = coordinates with need > 0 the box hits), a refuted pair
          with B refutes the same pair with B2 (replace B2 by B in any completion; see the comment at the rule).
Passes iff every pair is refuted at depth 2, is a listed hard pair whose mark-2 boxes are all refuted at depth 3, or follows
from such pairs by the swap rule. Also asserts that no closed box holds two marks.
Usage: python -I check_tree.py   (run in work/v2/c841)"""
import sys, json, numpy as np, scipy.sparse as sp
SHARD = len(sys.argv) > 2 and sys.argv[1] == '--shard'
if SHARD:                                  # shards read the model their parent just built and saved (saves about 1 GB each)
    z_ = np.load('check_model.npz'); K = sp.csr_matrix((z_['d'], z_['i'], z_['p']), shape=tuple(z_['shape'])); need = z_['need']; MB = [z_['m%d' % t] for t in range(5)]
    nC = K.shape[1] - 55; boxkey = [(int(x), int(y)) for x, y in z_['keys']]
else:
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
    boxkey = [(sum(1 << i for i in b[0]), sum(1 << j for j in b[1])) for b in closed]
    np.savez('check_model.npz', d=K.data, i=K.indices, p=K.indptr, shape=K.shape, need=need, keys=np.array(boxkey, np.int64), **{'m%d' % t: MB[t] for t in range(5)})
    del rr, cc, Cs, frontier
n0, n1 = len(MB[0]), len(MB[1])

import time
from numba import njit
@njit(cache=True)
def mark(cov, rows, L, o):                 # set bit (r, o[i]) for i < L[q], r = rows[q]: the pairs this certificate refutes
    for q in range(len(rows)):
        r = rows[q]
        for i in range(L[q]):
            c = o[i]; cov[r, c >> 3] |= np.uint8(128 >> (c & 7))
t0 = time.time()
def scores(Y):
    Y = np.array(Y, dtype=np.int64); assert len(Y) == nC + 55 and (Y >= 0).all()
    return Y, K @ Y
act = np.where(need > 0)[0]; apos = -np.ones(len(need), np.int64); apos[act] = np.arange(len(act)); AW = (len(act) + 63) // 64
def actbits(idx):
    out = np.zeros((len(idx), AW), np.uint64)
    for r, k in enumerate(idx):
        p = apos[K.indices[K.indptr[k]:K.indptr[k + 1]]]; p = p[p >= 0]
        for q in p: out[r, q >> 6] |= np.uint64(1) << np.uint64(q & 63)
    return out
@njit(cache=True)
def domlists(Bm):                                 # CSR lists: for each i, every j != i whose bits contain those of i
    n, w = Bm.shape; cnt = np.zeros(n + 1, np.int64)
    for i in range(n):
        for j in range(n):
            if i == j: continue
            ok = True
            for t in range(w):
                if (Bm[i, t] & ~Bm[j, t]) != 0: ok = False; break
            if ok: cnt[i + 1] += 1
    ptr = np.cumsum(cnt); ind = np.empty(ptr[-1], np.int64); fill = ptr[:-1].copy()
    for i in range(n):
        for j in range(n):
            if i == j: continue
            ok = True
            for t in range(w):
                if (Bm[i, t] & ~Bm[j, t]) != 0: ok = False; break
            if ok: ind[fill[i]] = j; fill[i] += 1
    return ptr, ind
import subprocess, os
# Depth-2 marking may skip any pair without risk of a false pass, so shards mark only undominated rows and columns (no strict
# dominator, lowest index among equals); the swap rule at the end must then recover every other pair from these.
key = lambda k: boxkey[k]
def undominated(idx, ptr, ind, bits):
    return np.array([i for i in range(len(idx)) if not any((bits[j] != bits[i]).any() or j < i for j in ind[ptr[i]:ptr[i + 1]])], np.int64)
def pairkey(line): h = json.loads(line[:line.index(', "Y"')] + '}') if ', "Y"' in line else json.loads(line); return tuple(h['b0']), tuple(h['b1'])
NSH = int(os.environ.get('CHECK_SHARDS', '4'))   # parallel shards (result does not depend on it)
if SHARD:        # worker: certificates with index % NSH == shard
    z_ = np.load('check_und.npz'); u0, u1 = z_['u0'], z_['u1']; MB0u = MB[0][u0]; MB1u = MB[1][u1]
    sh = int(sys.argv[2]); cov = np.zeros((n0, (n1 + 7) // 8), np.uint8); ncert = 0; idx = -1
    def flush(batch):                     # scores for 64 certificates in one sparse product (same integers as K @ Y each)
        global ncert
        Ys = [np.array(y, dtype=np.int64) for y in batch]
        for y in Ys: assert len(y) == nC + 55 and (y >= 0).all()
        SC = K @ np.stack(Ys, axis=1)
        for c, Y in enumerate(Ys):
            sc = SC[:, c]
            thr = int((need * Y).sum()) - sum(int(sc[MB[t]].max()) for t in (2, 3, 4)) - 5 * int(sc.max())
            s0 = sc[MB0u]; s1 = sc[MB1u]
            o = np.argsort(s1, kind='stable'); s1s = s1[o]
            L = np.searchsorted(s1s, thr - s0, side='left')
            rows = np.nonzero(L)[0]
            if len(rows): mark(cov, u0[rows], L[rows], u1[o])
            ncert += 1
    batch = []
    for fn in ('certs.jsonl', 'certs2.jsonl'):
        for line in open(fn):
            idx += 1
            if idx % NSH != sh: continue
            batch.append(json.loads(line)['Y'])
            if len(batch) == 64: flush(batch); batch = []
    if batch: flush(batch)
    np.save('cov_shard%d.npy' % sh, cov); t2 = time.time() - t0
    # depth 3: hard pairs number sh, sh + NSH, ... of the sorted list; a pair is good iff every mark-2 box is refuted
    pos = {key(k): k for k in range(len(boxkey))}; S0 = set(MB[0].tolist()); S1 = set(MB[1].tolist())
    mine = {p: [] for p in sorted({pairkey(l) for l in open('tree_hard.jsonl')})[sh::NSH]}; good = []
    for line in open('tree_d3.jsonl'):
        p = pairkey(line)
        if p in mine: mine[p].append(np.array(json.loads(line)['Y'], dtype=np.int64))
    for p, Ys in mine.items():
        k0, k1 = pos[p[0]], pos[p[1]]; assert k0 in S0 and k1 in S1, 'hard pair is not a (mark-0, mark-1) pair'
        if not Ys: continue
        for y in Ys: assert len(y) == nC + 55 and (y >= 0).all()
        Y = np.stack(Ys, axis=1); SC = K @ Y
        thr = need @ Y - SC[k0] - SC[k1] - SC[MB[3]].max(0) - SC[MB[4]].max(0) - 5 * SC.max(0)
        if (SC[MB[2]] < thr).any(1).all(): good.append(p)
    json.dump(good, open('check_d3_%d.json' % sh, 'w')); print('depth 2 %.0fs, hard pairs' % t2, len(mine), 'good', len(good), '|', end=' ')
    print('shard', sh, 'certs', ncert, '%.0fs' % (time.time() - t0), flush=True)
    raise SystemExit(0)
ab0, ab1 = actbits(MB[0]), actbits(MB[1]); p1, i1 = domlists(ab1); p0, i0 = domlists(ab0)
np.savez('check_und.npz', u0=undominated(MB[0], p0, i0, ab0), u1=undominated(MB[1], p1, i1, ab1))
procs = [subprocess.Popen([sys.executable, '-I', os.path.abspath(__file__), '--shard', str(i)], env=dict(os.environ, CHECK_SHARDS=str(NSH))) for i in range(NSH)]
assert all(p.wait() == 0 for p in procs), 'a shard failed'
cov = np.load('cov_shard0.npy')
for i in range(1, NSH): cov |= np.load('cov_shard%d.npy' % i)
ncert = sum(1 for fn in ('certs.jsonl', 'certs2.jsonl') for _ in open(fn))
def popfree(cv):                                  # unset bits among the n0 x n1 real pairs (padding bits ignored)
    full = n0 * n1
    return full - int(np.bitwise_count(cv[:, :n1 // 8]).sum()) - (int(np.bitwise_count(cv[:, n1 // 8] & np.uint8((0xFF << (8 - n1 % 8)) & 0xFF)).sum()) if n1 % 8 else 0)
print('depth-2 certificates', ncert, 'pairs', n0 * n1, 'not refuted at depth 2', popfree(cov), flush=True)
# Structural fact used by the slot model: no closed box holds two marks, so the five mark boxes are distinct boxes.
for a_ in range(5):
    for b_ in range(a_ + 1, 5): assert not set(MB[a_].tolist()) & set(MB[b_].tolist()), 'a box holds two marks'
# Depth 3: every listed hard pair (named by content) must have all its mark-2 boxes refuted; verified pairs count as refuted.
pos = {key(k): k for k in range(len(boxkey))}
r0 = {int(k): r for r, k in enumerate(MB[0])}; c1 = {int(k): c for c, k in enumerate(MB[1])}
hard = sorted({pairkey(l) for l in open('tree_hard.jsonl')}); good = set()
for i in range(NSH): good |= {(tuple(a), tuple(b)) for a, b in json.load(open('check_d3_%d.json' % i))}
assert good <= set(hard)
for pair in good:
    k0, k1 = pos[pair[0]], pos[pair[1]]; r, c = r0[k0], c1[k1]; cov[r, c >> 3] |= np.uint8(128 >> (c & 7))
bad = len(hard) - len(good)
print('hard pairs listed', len(hard), 'verified at depth 3', len(hard) - bad, '%.0fs' % (time.time() - t0), flush=True)
# Swap rule. Let act(B) = the coordinates with need > 0 that box B hits (required cells not covered by a, b, R0, T, and rows and
# columns whose degree quota is not met by them). If B and B2 both hold mark t and act(B) contains act(B2), then replacing B2 by B
# in any completion keeps every required cell covered, never lowers a needed degree, and keeps mark t covered (the other slots do
# not change), so a refuted pair with B refutes the same pair with B2. Dominator lists are complete (every B with act(B) a superset
# of act(B2), ties included) and containment is transitive, so one pass over slot 1, then one over slot 0, closes the refuted set.
@njit(cache=True)
def close_cols(cov, n1, ptr, ind):
    n0 = cov.shape[0]; added = 0
    for r in range(n0):
        for c in range(n1):
            if (cov[r, c >> 3] >> (7 - (c & 7))) & 1: continue
            for q in range(ptr[c], ptr[c + 1]):
                d = ind[q]
                if (cov[r, d >> 3] >> (7 - (d & 7))) & 1: cov[r, c >> 3] |= np.uint8(128 >> (c & 7)); added += 1; break
    return added
@njit(cache=True)
def close_rows(cov, n1, ptr, ind):
    n0 = cov.shape[0]; added = 0
    for r in range(n0):
        for c in range(n1):
            if (cov[r, c >> 3] >> (7 - (c & 7))) & 1: continue
            for q in range(ptr[r], ptr[r + 1]):
                d = ind[q]
                if (cov[d, c >> 3] >> (7 - (c & 7))) & 1: cov[r, c >> 3] |= np.uint8(128 >> (c & 7)); added += 1; break
    return added
a1 = close_cols(cov, n1, p1, i1); a0 = close_rows(cov, n1, p0, i0)
left = popfree(cov)
print('swap rule: dominator links', len(i0), '+', len(i1), 'pairs added', a1, '+', a0, 'pairs left', left, '%.0fs' % (time.time() - t0))
print('ALL CASES REFUTED: NO SOLUTION' if left == 0 else 'INCOMPLETE (expected while the run is in progress)')

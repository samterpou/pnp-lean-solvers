"""Separate check of GPU depth-3 pairs: plain scipy int64, no marklib/torch. Each pair must have every mark-2 box refuted."""
import json, numpy as np, scipy.sparse as sp, random, time
t0 = time.time(); z = np.load('gpu/lab/cache.npz'); need = z['need'].astype(np.int64); MB = [z['MB%d' % t] for t in range(5)]; K = sp.csr_matrix((z['data'], z['indices'], z['indptr'])); K.resize(len(z['K']), int(z['NY']))
D = [d for d in map(json.loads, open('done3.jsonl')) if d.get('src') == 'gpu2']; P = random.Random(4).sample(D, min(40, len(D))); want = {(d['k0'], d['k1']): [] for d in P}
with open('certs3.jsonl', 'rb') as f: f.seek(0, 2); n = f.tell(); f.seek(max(0, n - 40_000_000)); f.readline(); L = f.read().splitlines()
for l in L:
    try: c = json.loads(l)
    except ValueError: continue
    if (c['k0'], c['k1']) in want: want[c['k0'], c['k1']].append(c['Y'])
bad = 0; nc = 0
for (a, b), Ys in want.items():
    Y = np.array(Ys, np.int64); assert Y.min() >= 0; S = K @ Y.T; thr = Y @ need - S[a] - S[b] - S[MB[3]].max(0) - S[MB[4]].max(0) - 5 * S.max(0); nc += len(Ys)
    if not (S[MB[2]] < thr).any(1).all(): bad += 1; print('NOT CLOSED', a, b, len(Ys))
print('pairs checked %d of %d, certificates %d, failures %d, %.0fs' % (len(P), len(D), nc, bad, time.time() - t0))

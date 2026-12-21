"""GPU worker v3 (v2 + gpu/lab/fast.py solver over undominated boxes + marking on its own thread while the GPU solves) for og-c841bc0b6125: warm-started active-set solver (gpu/lab/gen.py). Alternates
 depth 2: pairs drawn with p ~ free partners of the row; certificates go to certs_gpu.jsonl, and pairs3.py re-verifies and marks them exactly;
 depth 3: hard pairs not in done3.jsonl; every kept certificate is evaluated in exact int64 arithmetic here, and check_tree.py re-checks all of them.
          A pair is written (certs3 then done3) only when every mark-2 box is refuted; a pair still open after 12 rounds goes to gpu3_fail.jsonl.
Never writes cov.npy, certs2.jsonl or hard.jsonl. Run only while hard3p.py is stopped (both write certs3/done3). Stop: GPU_STOP."""
import sys, os, time, json, threading, queue, numpy as np, psutil
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.argv = sys.argv[:1]
if os.path.exists('gpu.lock'):
    try:
        p = int(open('gpu.lock').read())
        if psutil.pid_exists(p) and any('gpu_worker' in a for a in psutil.Process(p).cmdline()): print('gpu.lock held; exiting'); sys.exit(0)
    except (ValueError, psutil.Error): pass
open('gpu.lock', 'w').write(str(os.getpid()))
import numba; numba.set_num_threads(4)
sys.path.insert(0, 'gpu/lab'); from fast import *; import marklib
IT = int(os.environ.get('GPU_ITERS', '700')); B = 512; M2 = MB[2]; B2 = (KB, W); B3 = (KB[1:], W[1:]); LK = threading.Lock(); jobs = queue.Queue(maxsize=1); err = []; n1 = len(MB[1]); rng = np.random.default_rng()
log = lambda *a: print(time.strftime('%H:%M:%S'), *a, flush=True)
def tail_bank(q):
    with open('certs2.jsonl', 'rb') as f:
        f.seek(0, 2); n = f.tell(); f.seek(n - 16_000_000); L = f.read().split(b'\n')[1:-1]
    Y = np.array([json.loads(l)['Y'] for l in L[-q:]], np.float64); return Y / (Y @ need)[:, None]
R = 8192; bk = torch.zeros(R, AP, device=D); y0 = tail_bank(R); bk[:len(y0), :A] = torch.tensor(y0[:, act], dtype=torch.float32, device=D); ptr = 0
def add_bank(Y):
    global ptr
    ix = (ptr + torch.arange(len(Y), device=D)) % R; bk[ix, :A] = torch.tensor(Y, dtype=torch.float32, device=D); ptr = (ptr + len(Y)) % R
cov = np.load('cov.npy'); covt = os.path.getmtime('cov.npy'); failed = set(); out = open('certs_gpu.jsonl', 'a'); st = {'c2': 0, 'fresh': 0, 'p3': 0, 'c3': 0}
freecnt = lambda: np.where(u0, np.bitwise_count(m1[None, :] & ~cov).sum(1).astype(np.int64), 0)
def warm_f(fix, blk, w, bank):                       # warm_g with the maxima taken over undominated boxes only (same values)
    fx = torch.tensor(np.asarray(fix), device=D); V = []
    for i in range(0, len(bank), 1024):
        bt = bank[i:i + 1024].t(); V.append(torch.einsum('bfa,aq->bq', K[fx], bt) + sum(q * (X @ bt).max(0).values for q, X in zip(w, blk))[None, :])
    v, j = torch.cat(V, 1).min(1); return v, bank[j].t()
def marker():                                        # single consumer: exact marking of the local coverage copy, then hand over to the engine
    while True:
        fix, v, YI = jobs.get()
        try:
            with LK:
                before = int(freecnt().sum())
                for i in range(0, len(YI), 64): marklib.mark_many(YI[i:i + 64], cov, Ki, NEEDi, MB)
                st['fresh'] += before - int(freecnt().sum())
            out.write(''.join(json.dumps({'k0': f[0], 'nU': 1, 'lp': float(x), 'Y': y.tolist(), 'src': 'gpu3'}) + '\n' for f, x, y in zip(fix, v, YI))); out.flush(); st['c2'] += len(YI)
        except Exception as e: err.append(repr(e)); log('marker error', repr(e))
        jobs.task_done()
def depth2():
    rf = freecnt(); rows = np.nonzero(rf)[0]
    if not len(rows): return False
    pick = rng.choice(rows, min(B, len(rows)), replace=False, p=rf[rows] / rf[rows].sum()); ts = []
    for r in pick: U = np.nonzero(np.unpackbits(m1 & ~cov[r])[:n1])[0]; ts.append((int(r), int(rng.choice(U))))
    fix = [(int(MB[0][r]), int(MB[1][i])) for r, i in ts]
    for r, i in ts: cov[r, i >> 3] |= np.uint8(128 >> (i & 7))        # local copy only: a pair the GPU cannot refute is left to the CPU engine
    _, Yw = warm_f(fix, *B2, bk); v, Y = solve_f(fix, *B2, it=IT, th0=logits(Yw)); I = np.nonzero(v < 1)[0]
    if len(I): add_bank(Y[I]); jobs.put(([fix[i] for i in I], v[I], ints(Y[I])))      # waits here if marking is a full batch behind
    return True
def readl(f): return [json.loads(l) for l in open(f)] if os.path.exists(f) else []
def backlog():
    skip = {(d['k0'], d['k1']) for d in readl('done3.jsonl') + readl('gpu3_fail.jsonl')}
    return [p for p in dict.fromkeys((h['k0'], h['k1']) for h in readl('hard.jsonl')) if p not in skip]
def depth3(P):
    left = {p: np.ones(len(M2), bool) for p in P}; keep = {p: [] for p in P}; b3 = bk
    for rd in range(12):
        ts = [(p[0], p[1], int(k)) for p in P if left[p].any() for k in rng.choice(M2[left[p]], min(max(8, 512 // len(P)), int(left[p].sum())), replace=False)]
        if not ts: break
        _, Yw = warm_f(ts, *B3, b3); v, Y = solve_f(ts, *B3, it=500 if rd < 6 else 1500, th0=logits(Yw)); YI = ints(Y)
        with LK: S = marklib.scores(Ki.data, Ki.indices, Ki.indptr, np.ascontiguousarray(YI.T)); mx = S[MB[3]].max(0) + S[MB[4]].max(0) + 5 * S.max(0); nd_ = YI @ NEEDi; S2 = S[M2]
        by = {}
        for q, t in enumerate(ts): by.setdefault(t[:2], []).append(q)
        for p, qs in by.items():
            H = S2[:, qs] < (nd_[qs] - S[p[0], qs] - S[p[1], qs] - mx[qs])
            while True:                                          # greedy: keep the certificate refuting most open boxes
                g = (H & left[p][:, None]).sum(0); j = int(g.argmax())
                if g[j] == 0: break
                left[p] &= ~H[:, j]; keep[p].append((H[:, j].copy(), {'k0': p[0], 'k1': p[1], 'lp': float(v[qs[j]]), 'Y': YI[qs[j]].tolist()}))
        b3 = torch.cat([b3, torch.nn.functional.pad(torch.tensor(Y, dtype=torch.float32, device=D), (0, AP - A))])
    for p in P:
        if left[p].any(): open('gpu3_fail.jsonl', 'a').write(json.dumps({'k0': p[0], 'k1': p[1], 'left': int(left[p].sum())}) + '\n'); log('depth3 FAIL', p, int(left[p].sum())); continue
        tot = sum(h.astype(np.int32) for h, _ in keep[p]); C = []
        for h, c in keep[p]:                                     # drop certificates made redundant by later ones
            if (tot[h] >= 2).all(): tot -= h
            else: C.append(c)
        assert (tot >= 1).all()
        with open('certs3.jsonl', 'a') as f: f.write(''.join(json.dumps(c) + '\n' for c in C))
        with open('done3.jsonl', 'a') as f: f.write(json.dumps({'k0': p[0], 'k1': p[1], 'certs': len(C), 'src': 'gpu2'}) + '\n')
        st['p3'] += 1; st['c3'] += len(C)
threading.Thread(target=marker, daemon=True).start(); log('gpu worker3 start it', IT); T0 = time.time(); n = 0; T2 = T3 = 0.
while not os.path.exists('GPU_STOP'):
    try:
        mt = os.path.getmtime('cov.npy')
        if mt != covt:
            new = np.load('cov.npy')
            with LK: cov |= new
            covt = mt
    except Exception: time.sleep(1)
    off = int(open('gpu_off.txt').read() or 0) if os.path.exists('gpu_off.txt') else 0
    did = False
    if os.path.getsize('certs_gpu.jsonl') - off < 8_000_000: t = time.time(); did = depth2(); T2 += time.time() - t     # wait if the engine is behind
    q = backlog() if os.path.exists('HARD3_STOP') else []
    if len(q) >= 16 or (q and not did): t = time.time(); depth3(q[:16]); T3 += time.time() - t; did = True      # batched: a single pair costs almost as much as 16
    n += 1
    if n % 4 == 0 or not did:
        log('cycle', n, 'd2 certs', st['c2'], 'fresh', st['fresh'], '= %.0f/s' % (st['fresh'] / max(1, T2)), '(%.0fs)' % T2, '| d3 pairs', st['p3'], 'certs/pair %.0f' % (st['c3'] / max(1, st['p3'])), '= %.0f/min' % (60 * st['p3'] / max(1, T3)), 'backlog', len(q), '| behind', os.path.getsize('certs_gpu.jsonl') - off)
    if err: break                                    # the supervisor restarts the worker
    if not did: jobs.join(); cov[:] = np.load('cov.npy'); time.sleep(20)
    if psutil.virtual_memory().percent > 85: log('RAM GUARD stop'); break
jobs.join(); os.remove('gpu.lock')

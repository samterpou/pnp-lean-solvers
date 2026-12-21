"""pairs3: pairs2 with (1) the LP matrix in shared memory (workers attach, never load the box tables), (2) no per-solve matrix
rebuild, (3) numba marking (covlib), (4) a single-instance lock, (5) targeting option --target row|pair|top|rf2
(top = distinct rows among the max(200, 8 NW) with most uncovered partners; row = random row then random partner, as pairs2; pair = uniform random uncovered pair, weighting rows by what is left).
Certificate format and rule identical to pairs2 (integer Y; refutes (B0,B1) with s(B0)+s(B1) < thr).
Usage: python pairs3.py NW [--target rf2] [--dominance] [--minutes M]   (exit 3 = hung LP, restart; 0 = done/paused)"""
import sys, os, json, time, random, numpy as np, multiprocessing as mp, psutil
SCALE = 10 ** 6
def lp(K, need, BLK):                      # same column-generation LP as pairprobe_lib.lp_blocks, K given
    import highspy
    nY = K.shape[1]; INF = highspy.kHighsInf
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1)
    for v in range(nY): h.addVar(0, INF)
    for t in range(len(BLK)): h.addVar(-INF, INF)
    cost = np.zeros(nY + len(BLK)); cost[nY:] = [m for _, m in BLK]
    h.changeColsCost(len(cost), np.arange(len(cost), dtype=np.int32), cost)
    nz = np.where(need > 0)[0]; h.addRow(1, 1, len(nz), nz.astype(np.int32), need[nz])
    Yv = need / need.sum(); added = [set() for _ in BLK]; first = True
    while True:
        new = 0; sc = K @ Yv
        for t, (idx, m) in enumerate(BLK):
            s = sc[idx]; uv = -1e18 if first else h.getSolution().col_value[nY + t]
            if len(s) > 60: part = np.argpartition(-s, 60)[:60]; order = part[np.argsort(-s[part])]
            else: order = np.argsort(-s)
            for o in order:
                if s[o] <= uv + 1e-9: break
                k = int(idx[o])
                if k in added[t]: continue
                added[t].add(k); new += 1; a, b = K.indptr[k], K.indptr[k + 1]
                h.addRow(-INF, 0, b - a + 1, np.append(K.indices[a:b], nY + t).astype(np.int32), np.append(K.data[a:b], -1.0))
        if new == 0: break
        first = False; h.run(); Yv = np.array(h.getSolution().col_value[:nY])
    return h.getInfo().objective_function_value, Yv
SH = {}
def attach(meta):
    from multiprocessing import shared_memory
    import scipy.sparse as sp
    arrs = {}
    for name, (shm, shape, dt) in meta.items():
        m = shared_memory.SharedMemory(name=shm); SH[name] = m
        arrs[name] = np.ndarray(shape, dtype=dt, buffer=m.buf)
    return arrs
def init(meta):
    global K, NEED, MBW, NB
    import scipy.sparse as sp
    a = attach(meta); NB = int(a['indptr'].shape[0] - 1)
    K = sp.csr_matrix((a['data'], a['indices'], a['indptr']), shape=(NB, int(a['need'].shape[0])), copy=False)
    NEED = a['need']; MBW = [a['MB%d' % t] for t in range(5)]
def work(task):
    k0, U = task
    BLK = [(np.array([k0]), 1), (np.array(U), 1), (MBW[2], 1), (MBW[3], 1), (MBW[4], 1), (np.arange(NB), 5)]
    v, Yv = lp(K, NEED, BLK)
    return k0, U, v, np.maximum(0, np.floor(Yv * SCALE)).astype(np.int64).tolist()
def lock_or_die():
    if os.path.exists('engine.lock'):
        try:
            pid = int(open('engine.lock').read().split()[0])
            if psutil.pid_exists(pid) and any(a.endswith(('pairs2.py', 'pairs3.py')) for a in psutil.Process(pid).cmdline()):
                print('another engine holds engine.lock (pid %d); exiting' % pid, flush=True); raise SystemExit(0)
        except (ValueError, psutil.Error): pass
    open('engine.lock', 'w').write('%d pairs3\n' % os.getpid())
if __name__ == '__main__':
    from multiprocessing import shared_memory
    import pairprobe_lib as C
    from covlib import mark as cmark, undominated
    import marklib, numba; numba.set_num_threads(4)
    NW = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    TARGET = sys.argv[sys.argv.index('--target') + 1] if '--target' in sys.argv else 'row'
    MINUTES = float(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 1e9
    lock_or_die(); T0 = time.time()
    Kf = C.Kpar.tocsr().astype(np.float64); Kf.sort_indices()
    Ki = Kf.astype(np.int64); need = C.need_par.astype(np.int64); MB = [np.asarray(m, np.int64) for m in C.MB]
    src = {'data': Kf.data, 'indices': Kf.indices.astype(np.int32), 'indptr': Kf.indptr.astype(np.int64), 'need': C.need_par.astype(np.float64)}
    for t in range(5): src['MB%d' % t] = MB[t]
    meta = {}; keep = []
    for name, arr in src.items():
        m = shared_memory.SharedMemory(create=True, size=max(1, arr.nbytes)); keep.append(m)
        np.ndarray(arr.shape, dtype=arr.dtype, buffer=m.buf)[:] = arr; meta[name] = (m.name, arr.shape, arr.dtype.str)
    del C.Kpar
    MB0, MB1 = MB[0], MB[1]; n0, n1 = len(MB0), len(MB1)
    pos0 = {int(k): i for i, k in enumerate(MB0)}; pos1 = {int(k): i for i, k in enumerate(MB1)}
    mark = lambda Y, cov: cmark(Y, cov, Ki, need, MB)
    files = ['certs.jsonl', 'certs2.jsonl']
    cov = np.load('cov.npy'); done = json.load(open('cov_n.json'))
    for f in files:
        lines = open(f).read().splitlines()
        for l in lines[done.get(f, 0):]: mark(json.loads(l)['Y'], cov)
        done[f] = len(lines)
    for l in open('hard.jsonl'):
        c = json.loads(l); i0, i1 = pos0[c['k0']], pos1[c['k1']]; cov[i0, i1 >> 3] |= np.uint8(128 >> (i1 & 7))
    goff = [int(open('gpu_off.txt').read() or 0) if os.path.exists('gpu_off.txt') else 0]
    def save():
        np.save('cov_tmp.npy', cov); os.replace('cov_tmp.npy', 'cov.npy'); json.dump(done, open('cov_n.json', 'w'))
        open('gpu_off.txt', 'w').write(str(goff[0]))
    save()
    DOM = '--dominance' in sys.argv          # target only pairs whose two boxes are undominated (others follow by the swap rule)
    if DOM:
        und0 = undominated(Kf, C.need_par, MB0); und1 = undominated(Kf, C.need_par, MB1)
        m1 = np.packbits(und1.astype(np.uint8), bitorder='big')
        print('dominance: undominated', int(und0.sum()), 'x', int(und1.sum()), flush=True)
        rowfree = lambda: np.where(und0, np.bitwise_count(m1[None, :] & ~cov).sum(axis=1).astype(np.int64), 0)
    else:
        rowfree = lambda: n1 - np.bitwise_count(cov).sum(axis=1).astype(np.int64)
    u0 = int(rowfree().sum()); print('pairs3 start', TARGET, 'NW', NW, 'uncovered', u0, flush=True)
    cf = open('certs2.jsonl', 'a'); hf = open('hard.jsonl', 'a'); lastsave = time.time(); rng = random.Random(time.time_ns())
    nrng = np.random.default_rng(time.time_ns() % (2 ** 32)); ncert = 0; nmiss = 0
    def pick_tasks():
        rf = rowfree(); rows = np.where(rf > 0)[0]
        if len(rows) == 0: return None
        if TARGET == 'top':
            top = rows[np.argsort(-rf[rows], kind='stable')[:max(200, NW * 8)]]
            pick = nrng.choice(top, size=min(NW * 2, len(top)), replace=False)
        elif TARGET == 'rf2':
            w = rf[rows].astype(float) ** 2; pick = nrng.choice(rows, size=min(NW * 2, len(rows)), replace=False, p=w / w.sum())
        elif TARGET == 'pair': pick = nrng.choice(rows, size=min(NW * 2, len(rows)), replace=False, p=rf[rows] / rf[rows].sum())
        else: pick = rng.sample(list(rows), min(NW * 2, len(rows)))
        out = []
        for r in pick:
            U = np.where((np.unpackbits(cov[r])[:n1] == 0) & (und1 if DOM else True))[0]
            out.append((int(MB0[r]), [int(MB1[int(rng.choice(list(U)))])]))
        return out
    status = 'PAUSED'
    with mp.Pool(NW, initializer=init, initargs=(meta,)) as pool:
        def get(a):
            try: return a.get(timeout=900)
            except mp.TimeoutError:
                print('HANG: LP result timed out; saving and exiting for restart', flush=True); save(); pool.terminate(); os._exit(3)
        def handle(res):
            k0, U, v, Y = res
            if v < 1 and np.isfinite(v) and mark(Y, cov) is not None:
                cf.write(json.dumps({'k0': k0, 'nU': len(U), 'lp': v, 'Y': Y}) + '\n'); cf.flush(); done['certs2.jsonl'] += 1; cnt['cert'] += 1
                r = pos0[k0]; i1 = pos1[U[0]]
                if not (cov[r, i1 >> 3] >> (7 - (i1 & 7))) & 1:      # rounded certificate missed its own target (LP just
                    cnt['miss'] += 1                                 # below 1): send the pair to depth 3, never retry it
                    hf.write(json.dumps({'k0': k0, 'k1': U[0], 'lp': v, 'why': 'rounding'}) + '\n'); hf.flush(); cov[r, i1 >> 3] |= np.uint8(128 >> (i1 & 7))
            else:
                r = pos0[k0]; i1 = pos1[U[0]]
                if (cov[r, i1 >> 3] >> (7 - (i1 & 7))) & 1: return
                hf.write(json.dumps({'k0': k0, 'k1': U[0], 'lp': v}) + '\n'); hf.flush(); cov[r, i1 >> 3] |= np.uint8(128 >> (i1 & 7))
        def ingest(maxn=64):                     # GPU certificates: exact re-verification and marking (marklib, tested identical to covlib), then copy to certs2.jsonl
            if not os.path.exists('certs_gpu.jsonl'): return 0
            with open('certs_gpu.jsonl', 'rb') as g: g.seek(goff[0]); data = g.read(400_000)
            L = data[:data.rfind(b'\n') + 1].splitlines(True)[:maxn]
            if not L: return 0
            ds = [json.loads(l) for l in L]; marklib.mark_many([d['Y'] for d in ds], cov, Ki, need, MB)
            cf.write(''.join(json.dumps({'k0': d['k0'], 'nU': 1, 'lp': d['lp'], 'Y': d['Y'], 'src': 'gpu'}) + '\n' for d in ds)); cf.flush()
            done['certs2.jsonl'] += len(ds); cnt['gpu'] += len(ds); goff[0] += sum(map(len, L)); open('gpu_off.txt', 'w').write(str(goff[0])); return len(ds)
        cnt = {'cert': 0, 'miss': 0, 'gpu': 0}; pending = []; lastlog = 0     # pipeline: keep 2 NW LPs in flight, refill as each finishes
        while True:
            if len(pending) <= NW * 2 - max(1, NW // 2):
                busy = {t[0] for _, _, t in pending}
                tasks = pick_tasks()
                if tasks is None and not pending: status = 'DONE'; break
                for t in (tasks or []):
                    if len(pending) >= NW * 2: break
                    if t[0] in busy: continue
                    busy.add(t[0]); pending.append((pool.apply_async(work, (t,)), time.time(), t))
            still = []; got = 0
            for a_, t0_, t_ in pending:
                if a_.ready(): handle(a_.get()); got += 1
                elif time.time() - t0_ > 900:
                    print('HANG: LP result timed out; saving and exiting for restart', flush=True); save(); pool.terminate(); os._exit(3)
                else: still.append((a_, t0_, t_))
            pending = still; got += ingest()
            if not got: time.sleep(0.02)
            if time.time() - lastlog > 5:
                lastlog = time.time(); u = int(rowfree().sum())
                print(time.strftime('%H:%M:%S'), 'certs2', done['certs2.jsonl'], 'uncovered', u, 'new/cert %.0f' % ((u0 - u) / max(1, cnt['cert'])),
                      'miss', cnt['miss'], 'gpu', cnt['gpu'], 'inflight', len(pending), 'ram', psutil.virtual_memory().percent, flush=True)
                if time.time() - lastsave > 300: save(); lastsave = time.time()
                if psutil.virtual_memory().percent > 85: print('RAM GUARD stop', flush=True); break
                if time.time() - T0 > MINUTES * 60: print('time limit', flush=True); break
    save(); [m.close() or m.unlink() for m in keep]
    try: os.remove('engine.lock')
    except OSError: pass
    print(status, flush=True)

"""Parallel depth-3 sweeper (same rule and files as hard3.py). For each pair (k0,k1) in hard.jsonl not in done3.jsonl, cover every
mark-2 box k2: LP with slots [k0],[k1],[k2],MB3,MB4,5 free; integer Y refutes every k2' with s(k2') < thr, where
thr = need.Y - s(k0) - s(k1) - max_MB3 s - max_MB4 s - 5 max s. An LP >= 1 (k2 not refuted) goes to hard4.jsonl.
Uses the pairs3 shared-memory LP. Usage: python hard3p.py NW"""
import sys, os, json, time, numpy as np, multiprocessing as mp, psutil
import pairs3 as P3
def sweep(task):
    k0, k1 = task; K, NEED, MBW, NB = P3.K, P3.NEED, P3.MBW, P3.NB
    Ki = K.astype(np.int64) if not hasattr(P3, 'KI') else P3.KI
    P3.KI = Ki; needI = NEED.astype(np.int64); MB2 = MBW[2]
    left = np.ones(len(MB2), bool); certs = []; h4 = []
    while left.any():
        k2 = int(MB2[np.where(left)[0][0]])
        BLK = [(np.array([k0]), 1), (np.array([k1]), 1), (np.array([k2]), 1), (MBW[3], 1), (MBW[4], 1), (np.arange(NB), 5)]
        v, Yv = P3.lp(K, NEED, BLK)
        Y = np.maximum(0, np.floor(Yv * 10 ** 6)).astype(np.int64); sc = Ki @ Y
        thr = int((needI * Y).sum()) - int(sc[k0]) - int(sc[k1]) - int(sc[MBW[3]].max()) - int(sc[MBW[4]].max()) - 5 * int(sc.max())
        hit = sc[MB2] < thr
        if hit[MB2 == k2].any(): certs.append({'k0': k0, 'k1': k1, 'lp': v, 'Y': Y.tolist()})
        else: h4.append({'k0': k0, 'k1': k1, 'k2': k2, 'lp': v}); left[MB2 == k2] = False
        left &= ~hit
    return k0, k1, certs, h4
if __name__ == '__main__':
    from multiprocessing import shared_memory
    import pairprobe_lib as C
    NW = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    if os.path.exists('hard3p.lock'):
        try:
            pid = int(open('hard3p.lock').read().split()[0])
            if psutil.pid_exists(pid) and any(a.endswith('hard3p.py') for a in psutil.Process(pid).cmdline()): print('already running'); raise SystemExit(0)
        except (ValueError, psutil.Error): pass
    open('hard3p.lock', 'w').write('%d\n' % os.getpid())
    Kf = C.Kpar.tocsr().astype(np.float64); Kf.sort_indices()
    src = {'data': Kf.data, 'indices': Kf.indices.astype(np.int32), 'indptr': Kf.indptr.astype(np.int64), 'need': C.need_par.astype(np.float64)}
    for t in range(5): src['MB%d' % t] = np.asarray(C.MB[t], np.int64)
    meta = {}; keep = []
    for name, arr in src.items():
        m = shared_memory.SharedMemory(create=True, size=max(1, arr.nbytes)); keep.append(m)
        np.ndarray(arr.shape, dtype=arr.dtype, buffer=m.buf)[:] = arr; meta[name] = (m.name, arr.shape, arr.dtype.str)
    del C.Kpar, Kf
    done = lambda: {(d['k0'], d['k1']) for d in map(json.loads, open('done3.jsonl'))} if os.path.exists('done3.jsonl') else set()
    inflight = set()
    with mp.Pool(NW, initializer=P3.init, initargs=(meta,)) as pool:
        pending = []
        while True:
            dn = done()
            todo = [(h['k0'], h['k1']) for h in map(json.loads, open('hard.jsonl'))]
            todo = [p for p in dict.fromkeys(todo) if p not in dn and p not in inflight]
            while todo and len(pending) < NW * 2:
                p = todo.pop(0); inflight.add(p); pending.append((pool.apply_async(sweep, (p,)), time.time()))
            still = []
            for a, t0 in pending:
                if not a.ready():
                    if time.time() - t0 > 1800:          # a pool worker died and its task was lost: exit for a clean restart
                        print(time.strftime('%H:%M:%S'), 'HANG: sweep result timed out; exiting for restart', flush=True); pool.terminate(); os._exit(3)
                    still.append((a, t0)); continue
                k0, k1, certs, h4 = a.get()
                with open('certs3.jsonl', 'a') as f: f.write(''.join(json.dumps(c) + '\n' for c in certs))
                with open('hard4.jsonl', 'a') as f: f.write(''.join(json.dumps(c) + '\n' for c in h4))
                with open('done3.jsonl', 'a') as f: f.write(json.dumps({'k0': k0, 'k1': k1, 'certs': len(certs)}) + '\n')
                inflight.discard((k0, k1)); print(time.strftime('%H:%M:%S'), 'pair', k0, k1, 'closed with', len(certs), 'certs', 'hard4', len(h4), flush=True)
            pending = still
            if os.path.exists('HARD3_STOP'): break
            time.sleep(2 if pending else 60)

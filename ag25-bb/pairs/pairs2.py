"""Row-restricted pair-cover engine for og-c841bc0b6125 (phase 2). Same certificate format as pairs.py
(integer Y; refutes every (B0,B1) with s(B0)+s(B1) < thr), but each LP fixes slot 0 to a row B0 and restricts
slot 1 to the still-uncovered partners U of that row, so one certificate tends to clear the whole row.
Falls back to a single pair when the restricted LP is >= 1. Coverage is saved to cov.npy (+ cov_n.txt)."""
import sys, os, json, time, random, numpy as np, multiprocessing as mp, psutil
SCALE = 10 ** 6
def init():
    global C
    import pairprobe_lib as C
def work(task):
    k0, U = task
    BLK = [(np.array([k0]), 1), (np.array(U), 1), (C.MB[2], 1), (C.MB[3], 1), (C.MB[4], 1), (np.arange(C.nb), 5)]
    v, Yv, K, need = C.lp_blocks(C.FIXED, BLK)
    return k0, U, v, np.maximum(0, np.floor(Yv * SCALE)).astype(np.int64).tolist()
if __name__ == '__main__':
    import pairprobe_lib as C
    NW = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    Ki = C.Kpar.astype(np.int64); need = C.need_par.astype(np.int64)
    MB0, MB1 = C.MB[0], C.MB[1]; n0, n1 = len(MB0), len(MB1)
    pos0 = {int(k): i for i, k in enumerate(MB0)}; pos1 = {int(k): i for i, k in enumerate(MB1)}
    nbytes = (n1 + 7) // 8
    lastmask = np.uint8((0xFF << (8 * nbytes - n1)) & 0xFF)
    def mark(Y, cov):
        Y = np.array(Y, np.int64); sc = Ki @ Y
        thr = int((need * Y).sum()) - sum(int(sc[C.MB[t]].max()) for t in (2, 3, 4)) - 5 * int(sc.max())
        s0 = sc[MB0]; s1 = sc[MB1]
        for c in range(0, n0, 2000):
            cov[c:c + 2000] |= np.packbits(s1[None, :] < (thr - s0[c:c + 2000])[:, None], axis=1)
        return thr
    files = ['certs.jsonl', 'certs2.jsonl']
    if os.path.exists('cov.npy'):
        cov = np.load('cov.npy'); done = json.load(open('cov_n.json'))
    else:
        cov = np.zeros((n0, nbytes), np.uint8); done = {f: 0 for f in files}
    for f in files:
        if not os.path.exists(f): continue
        lines = open(f).read().splitlines()
        for l in lines[done.get(f, 0):]: mark(json.loads(l)['Y'], cov)
        done[f] = len(lines)
    if os.path.exists('hard.jsonl'):
        for l in open('hard.jsonl'):
            c = json.loads(l); i0, i1 = pos0[c['k0']], pos1[c['k1']]; cov[i0, i1 >> 3] |= np.uint8(1 << (7 - (i1 & 7)))
    def save():
        np.save('cov_tmp.npy', cov); os.replace('cov_tmp.npy', 'cov.npy'); json.dump(done, open('cov_n.json', 'w'))
    save()
    rowfree = lambda: n1 - np.bitwise_count(cov).sum(axis=1).astype(np.int64)
    print('start uncovered', int(rowfree().sum()), flush=True)
    cf = open('certs2.jsonl', 'a'); hf = open('hard.jsonl', 'a'); lastsave = time.time(); rng = random.Random(1)
    with mp.Pool(NW, initializer=init) as pool:
        while True:
            rf = rowfree(); rows = np.where(rf > 0)[0]
            if len(rows) == 0: break
            pick = rng.sample(list(rows), min(NW * 2, len(rows)))   # random rows
            tasks = []
            for r in pick:
                U = np.where(np.unpackbits(cov[r])[:n1] == 0)[0]
                tasks.append((int(MB0[r]), [int(MB1[int(rng.choice(U))])]))   # single random uncovered pair
            for k0, U, v, Y in pool.imap_unordered(work, tasks):
                if v < 1:
                    mark(Y, cov); cf.write(json.dumps({'k0': k0, 'nU': len(U), 'lp': v, 'Y': Y}) + '\n'); cf.flush(); done['certs2.jsonl'] = done.get('certs2.jsonl', 0) + 1
                else:
                    r = pos0[k0]; U1 = [u for u in U if not (cov[r, pos1[u] >> 3] >> (7 - (pos1[u] & 7))) & 1]
                    if not U1: continue
                    k1 = rng.choice(U1)
                    k0_, U_, v2, Y2 = work((k0, [k1]))
                    if v2 < 1:
                        mark(Y2, cov); cf.write(json.dumps({'k0': k0, 'nU': 1, 'lp': v2, 'Y': Y2}) + '\n'); cf.flush(); done['certs2.jsonl'] = done.get('certs2.jsonl', 0) + 1
                    i1 = pos1[k1]; own = (cov[r, i1 >> 3] >> (7 - (i1 & 7))) & 1
                    if not own:
                        hf.write(json.dumps({'k0': k0, 'k1': k1, 'lp': v2}) + '\n'); hf.flush(); cov[r, i1 >> 3] |= np.uint8(1 << (7 - (i1 & 7)))
            u = int(rowfree().sum())
            print(time.strftime('%H:%M:%S'), 'certs2', done.get('certs2.jsonl', 0), 'uncovered', u, 'rows left', int((rowfree() > 0).sum()), 'ram', psutil.virtual_memory().percent, flush=True)
            if time.time() - lastsave > 300: save(); lastsave = time.time()
            if psutil.virtual_memory().percent > 85: print('RAM GUARD stop'); save(); break
    save(); print('DONE' if int(rowfree().sum()) == 0 else 'PAUSED', flush=True)

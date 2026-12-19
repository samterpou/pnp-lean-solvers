"""Depth-3 sweeps for og-c841bc0b6125: for each pair in hard.jsonl (depth-2 LP >= 1), cover every mark-2 box k2 by
1-D threshold certificates with slots 0, 1 fixed. Writes certs3.jsonl {k0,k1,Y}; a pair is closed when its sweep ends
with nothing left; a k2 whose own LP is >= 1 goes to hard4.jsonl. Resumable (skips pairs already in done3.jsonl)."""
import json, os, time, numpy as np
import pairprobe_lib as C
Ki = C.Kpar.astype(np.int64); need = C.need_par.astype(np.int64); MB2 = C.MB[2]
def done():
    return {(d['k0'], d['k1']) for d in map(json.loads, open('done3.jsonl'))} if os.path.exists('done3.jsonl') else set()
while True:
    todo = [(h['k0'], h['k1']) for h in map(json.loads, open('hard.jsonl'))]
    dn = done(); todo = [p for p in todo if p not in dn]
    if not todo: time.sleep(120); continue
    k0, k1 = todo[0]; left = np.ones(len(MB2), bool); n = 0
    with open('certs3.jsonl', 'a') as cf, open('hard4.jsonl', 'a') as hf:
        while left.any():
            k2 = int(MB2[np.where(left)[0][0]])
            BLK = [(np.array([k0]), 1), (np.array([k1]), 1), (np.array([k2]), 1), (C.MB[3], 1), (C.MB[4], 1), (np.arange(C.nb), 5)]
            v, Yv, K, nd = C.lp_blocks(C.FIXED, BLK)
            Y = np.maximum(0, np.floor(Yv * 10**6)).astype(np.int64); sc = Ki @ Y
            thr = int((need * Y).sum()) - int(sc[k0]) - int(sc[k1]) - int(sc[C.MB[3]].max()) - int(sc[C.MB[4]].max()) - 5 * int(sc.max())
            hit = sc[MB2] < thr
            if hit[MB2 == k2].any():
                cf.write(json.dumps({'k0': k0, 'k1': k1, 'lp': v, 'Y': Y.tolist()}) + '\n'); cf.flush(); n += 1
            else:
                hf.write(json.dumps({'k0': k0, 'k1': k1, 'k2': k2, 'lp': v}) + '\n'); hf.flush()
                left[MB2 == k2] = False
            left &= ~hit
    with open('done3.jsonl', 'a') as f: f.write(json.dumps({'k0': k0, 'k1': k1, 'certs': n}) + '\n')
    print(time.strftime('%H:%M:%S'), 'pair', k0, k1, 'closed with', n, 'certs', flush=True)

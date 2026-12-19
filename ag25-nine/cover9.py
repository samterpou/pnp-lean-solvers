"""og-e5a81bdc4ec2: integer weight certificates covering every first pair (X0, Y0).
A certificate is (X0, pattern, integer weights W on H) and certifies Y0 (with that pattern) when
  W(H) > W(X0) + W(Y0) + max_Xp W + max_Yp W + 5 max_N W + 3 max_any W,
all maxima over the full families (exact integer arithmetic). Usage: python cover9.py xi  -> certs_<xi>.jsonl"""
import sys, json, numpy as np
from lp9 import *
SCALE = 10 ** 6
import glob
xi = int(sys.argv[1]); tag = sys.argv[2] if len(sys.argv) > 2 else ''; x0 = int(Xi[xi]); Xp, pats = families(x0)
if tag == 'r': pats = pats[::-1]
if tag == 'm2': pats = pats[5:] + pats[:5]
out = open('certs_%d%s.jsonl' % (xi, tag), 'a')
def covered():
    s = set()
    for fn in glob.glob('certs_%d*.jsonl' % xi):
        for line in open(fn):
            try: c = json.loads(line)
            except Exception: continue
            s.update(c.get('covers', []))
    return s
KHi = KH.astype(np.int64)
ALL = np.arange(len(BOX))
for comb, Yc, Yp in pats:
    left = list(map(int, Yc)); ncert = 0
    while left:
        cv = covered(); left = [k for k in left if k not in cv]
        if not left: break
        y = left[-1] if tag == 'r' else (left[len(left) // 2] if tag.startswith('m') else left[0])
        v, w = solve(x0, np.array([y]), Xp, Yp)
        W = np.maximum(0, np.floor(w * SCALE)).astype(np.int64)
        sc = lambda idx: (KHi[idx] @ W)
        base = int(sc(np.array([x0]))[0]) + int(sc(Xp).max()) + int(sc(Yp).max()) + 5 * int(sc(NEU).max()) + 3 * int(sc(ALL).max())
        tot = int(W.sum())
        yv = sc(np.array(left))
        good = [left[k] for k in range(len(left)) if tot > base + int(yv[k])]
        if y not in good:
            print('LP pair not certified after rounding', xi, comb, y, v, flush=True); good = good or []
            left = left[1:]; out.write(json.dumps({'xi': xi, 'pattern': comb, 'FAIL': y, 'lp': v}) + '\n'); continue
        ncert += 1
        out.write(json.dumps({'xi': xi, 'x0': x0, 'pattern': comb, 'W': W.tolist(), 'total': tot, 'base': base,
                              'covers': good}) + '\n'); out.flush()
        gs = set(good); left = [k for k in left if k not in gs]
        print(xi, comb, 'cert', ncert, 'covers', len(good), 'left', len(left), 'lp', round(v, 4), flush=True)
print('DONE', xi, flush=True)

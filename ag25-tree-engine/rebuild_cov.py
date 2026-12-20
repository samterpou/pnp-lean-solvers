"""Rebuild cov.npy from ALL certificates (certs.jsonl, certs2.jsonl) + hard.jsonl, in 4 parallel shards. Writes cov.npy and
cov_n.json (line counts) so pairs3.py resumes exactly. Usage: python rebuild_cov.py"""
import sys, os, json, time, subprocess, numpy as np
FILES = ['certs.jsonl', 'certs2.jsonl']; NSH = 4
def setup():
    import pairprobe_lib as C
    return C.Kpar.astype(np.int64), C.need_par.astype(np.int64), C.MB
if len(sys.argv) > 2 and sys.argv[1] == '--shard':
    from covlib import mark
    sh, counts = int(sys.argv[2]), json.loads(sys.argv[3]); Ki, need, MB = setup(); t0 = time.time()
    cov = np.zeros((len(MB[0]), (len(MB[1]) + 7) // 8), np.uint8); idx = -1; n = 0
    for f in FILES:
        with open(f) as fh:
            for li, line in enumerate(fh):
                if li >= counts[f]: break
                idx += 1
                if idx % NSH != sh: continue
                if mark(json.loads(line)['Y'], cov, Ki, need, MB) is not None: n += 1
    np.save('rcov_shard%d.npy' % sh, cov); print('shard', sh, 'certs', n, '%.0fs' % (time.time() - t0), flush=True); raise SystemExit(0)
counts = {f: sum(1 for _ in open(f)) for f in FILES}; print('counts', counts, flush=True)
ps = [subprocess.Popen([sys.executable, os.path.abspath(__file__), '--shard', str(i), json.dumps(counts)]) for i in range(NSH)]
assert all(p.wait() == 0 for p in ps), 'shard failed'
cov = np.load('rcov_shard0.npy')
for i in range(1, NSH): cov |= np.load('rcov_shard%d.npy' % i)
Ki, need, MB = setup(); pos0 = {int(k): i for i, k in enumerate(MB[0])}; pos1 = {int(k): i for i, k in enumerate(MB[1])}
nh = 0
for l in open('hard.jsonl'):
    c = json.loads(l); i0, i1 = pos0[c['k0']], pos1[c['k1']]; cov[i0, i1 >> 3] |= np.uint8(128 >> (i1 & 7)); nh += 1
n1 = len(MB[1]); free = len(MB[0]) * n1 - int(np.unpackbits(cov, axis=1)[:, :n1].sum())
np.save('cov_tmp.npy', cov); os.replace('cov_tmp.npy', 'cov.npy'); json.dump(counts, open('cov_n.json', 'w'))
print('rebuilt: hard', nh, 'uncovered', free, flush=True)

"""Cache for GPU experiments: dense active-coordinate matrix, need, mark lists, undominated flags, a frozen coverage snapshot,
a fixed task list, and a bank of recent certificates (normalised so need.Y = 1). Read-only on the engine's files."""
import sys, json, numpy as np
sys.argv = sys.argv[:1]; sys.path.insert(0, '.')
import pairprobe_lib as C
K = C.Kpar.tocsr(); need = C.need_par.astype(np.float64); act = np.where(need > 0)[0]; MB = [np.asarray(m, np.int64) for m in C.MB]
z = np.load('gpu/und.npz'); u0, u1 = z['u0'], z['u1']; cov = np.load('cov.npy'); n1 = len(MB[1]); m1 = np.packbits(u1.astype(np.uint8))
free = np.where(u0[:, None], m1[None, :] & ~cov, 0); rows = np.nonzero(free.any(1))[0]; rng = np.random.default_rng(1)
pick = rng.choice(rows, 2048, replace=False)
b = [int(MB[1][rng.choice(np.nonzero(np.unpackbits(free[r])[:n1])[0])]) for r in pick]
with open('certs2.jsonl', 'rb') as f:
    f.seek(0, 2); n = f.tell(); f.seek(n - 16_000_000); L = f.read().split(b'\n')[1:-1]
Y = np.array([json.loads(l)['Y'] for l in L[-8192:]], np.float64); Y /= (Y @ need)[:, None]
np.save('gpu/lab/cov0.npy', cov)
np.savez('gpu/lab/cache.npz', K=K[:, act].toarray().astype(np.float32), act=act, need=need, NY=K.shape[1], MB0=MB[0], MB1=MB[1], MB2=MB[2], MB3=MB[3], MB4=MB[4],
         u0=u0, u1=u1, a=MB[0][pick], b=np.array(b), bank=Y[:, act].astype(np.float32), data=K.data.astype(np.int64), indices=K.indices, indptr=K.indptr)
print('bank', Y.shape, 'act', len(act), 'rows', len(rows), 'free', int(np.bitwise_count(free).sum()))

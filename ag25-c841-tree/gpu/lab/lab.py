import time, numpy as np, torch, scipy.sparse as sp, sys, psutil
sys.path.insert(0, '.'); import covlib
try: psutil.Process().nice(psutil.ABOVE_NORMAL_PRIORITY_CLASS)
except Exception: pass
D = 'xpu'; z = np.load('gpu/lab/cache.npz'); act = z['act']; need = z['need']; NEEDi = need.astype(np.int64); NY = int(z['NY']); MB = [z['MB%d' % t] for t in range(5)]
N = z['K'].shape[0]; A = len(act); AP = (A + 15) // 16 * 16
K = torch.zeros(N, AP, device=D); K[:, :A] = torch.tensor(z['K'], device=D); nd = torch.ones(AP, device=D); nd[:A] = torch.tensor(need[act], dtype=torch.float32, device=D)
msk = torch.zeros(AP, dtype=torch.bool, device=D); msk[:A] = True
Ki = sp.csr_matrix((z['data'], z['indices'], z['indptr']), shape=(N, NY)); BL = [torch.tensor(MB[t], device=D) for t in (2, 3, 4)] + [None]; W = [1, 1, 1, 5]
ta, tb = z['a'], z['b']; cov0 = np.load('gpu/lab/cov0.npy'); m1 = np.packbits(z['u1'].astype(np.uint8)); u0 = z['u0']
cnt = lambda c: int(np.bitwise_count(m1[None, :] & ~c)[u0].sum()); base = cnt(cov0)
bank = torch.zeros(len(z['bank']), AP, device=D); bank[:, :A] = torch.tensor(z['bank'], device=D)
def const(S): return sum(w * (S if b is None else S[b]).max(0).values for w, b in zip(W, BL))
def warm(a, b):
    """best bank certificate for each pair; returns (start v, logits)"""
    ka = torch.tensor(a, device=D); kb = torch.tensor(b, device=D); V = []
    for i in range(0, len(bank), 512):
        S = K @ bank[i:i + 512].t(); V.append(S[ka] + S[kb] + const(S)[None, :])
    v, j = torch.cat(V, 1).min(1); return v, bank[j].t()
def Yof(th): return torch.softmax(th.masked_fill(~msk[:, None], -1e30), 0) / nd[:, None]
def logits(Y, mix=0.02): Z = Y * nd[:, None]; return torch.log((1 - mix) * Z + mix / A)
def active(a, b, it, R, T, lr0, lr1, tau0, tau1=1e-4, th0=None, keep=2):
    B = len(a); c = torch.arange(B, device=D); ka = torch.tensor(a, device=D); kb = torch.tensor(b, device=D)
    th = (torch.zeros(AP, B, device=D) if th0 is None else th0.clone()).requires_grad_(True); opt = torch.optim.Adam([th], lr=lr0)
    Ks = K[ka] + K[kb]; hist = [[] for _ in BL]; best = torch.full((B,), 9., device=D); bY = torch.zeros(AP, B, device=D)
    for i in range(it + 1):
        if i % R == 0 or i == it:
            with torch.no_grad():
                Y = Yof(th); S = K @ Y; v = S[ka, c] + S[kb, c]; idx = []
                for j, bl in enumerate(BL):
                    tv, ti = torch.topk(S if bl is None else S[bl], T, dim=0); v = v + W[j] * tv[0]
                    hist[j] = (hist[j] + [ti if bl is None else bl[ti]])[-keep:]; idx.append(torch.cat(hist[j]))
                g = v < best; best = torch.where(g, v, best); bY = torch.where(g[None, :], Y, bY)
                sz = [len(x) for x in idx]; KA = K[torch.cat(idx).t()]
            if i == it: break
        f = i / max(1, it - 1); tau = tau0 * (tau1 / tau0) ** f; opt.param_groups[0]['lr'] = lr0 * (lr1 / lr0) ** f
        opt.zero_grad(); Yt = Yof(th).t(); s = torch.bmm(KA, Yt[:, :, None]).squeeze(-1) / tau
        v = (Ks * Yt).sum(1) + sum(w * tau * torch.logsumexp(x, 1) for w, x in zip(W, s.split(sz, 1))); v.sum().backward(); opt.step()
    return best.cpu().numpy(), bY[:A].t().double().cpu().numpy()
def score(name, v, Y, dt):
    c = cov0.copy(); n = 0
    for vi, y in zip(v, Y):
        if vi < 1:
            f = np.zeros(NY); f[act] = y; n += covlib.mark(np.floor(f * 1e6).astype(np.int64).tolist(), c, Ki, NEEDi, MB) is not None
    g = base - cnt(c); print('%-44s %5.1fs med v %.4f valid %d/%d fresh %5d = %.1f/s' % (name, dt, np.median(v), n, len(v), g, g / dt), flush=True); return g / dt

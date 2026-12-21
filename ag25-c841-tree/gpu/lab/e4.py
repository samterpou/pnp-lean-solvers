import time; T0 = time.time(); import sys; sys.path.insert(0, 'gpu/lab'); from gen import *
sync = torch.xpu.synchronize; assert bool(((K == 0) | (K == 1)).all()), 'K not 0/1'
print('setup %.0fs' % (time.time() - T0), flush=True)
def undom(X):            # i is dominated if some j != i has X_i <= X_j; among equal rows the lowest index survives
    n = len(X); sz = X.sum(1); order = torch.arange(n, device=D); keep = torch.ones(n, dtype=torch.bool, device=D)
    for i in range(0, n, 2048):
        k = torch.arange(i, min(n, i + 2048), device=D); G = X[k] @ X.t(); sup = G >= sz[k][:, None] - .5
        eq = sup & (sz[None, :] <= sz[k][:, None] + .5); bad = (sup & ~eq) | (eq & (order[None, :] < k[:, None])); keep[k] = ~bad.any(1)
    return keep
Ka = K[:, :A]; t = time.time(); UA = undom(Ka); sync(); print('undominated all: %d of %d, %.1fs' % (int(UA.sum()), N, time.time() - t), flush=True)
UB = [undom(Ka[b]) for b in BL[:3]]; print('marks 2-4:', [int(u.sum()) for u in UB], flush=True)
RB = [b[u] for b, u in zip(BL[:3], UB)] + [torch.nonzero(UA).squeeze(1)]
np.savez('gpu/lab/undom.npz', **{'b%d' % i: r.cpu().numpy() for i, r in enumerate(RB)})
Y = Yof(torch.randn(AP, 256, device=D) * 3); S = K @ Y; print('max identical on 256 random Y:', all(bool((S[r].max(0).values == (S if b is None else S[b]).max(0).values).all()) for r, b in zip(RB, BL)), flush=True); del S
KB = [K[r] for r in RB]                                 # one compact matrix per block: no gather of a big score matrix
def solve_u(fix, blk, w, it, R=10, T=64, lr0=.05, lr1=.004, tau0=3e-3, tau1=1e-4, th0=None, prof=None):
    fx = torch.tensor(np.asarray(fix), device=D); B = len(fx); th = th0.clone().requires_grad_(True); opt = torch.optim.Adam([th], lr=lr0)
    Ks = K[fx].sum(1); prev = None; best = torch.full((B,), 99., device=D); bY = torch.zeros(AP, B, device=D)
    for i in range(it + 1):
        if i % R == 0 or i == it:
            if prof is not None: sync(); t = time.time()
            with torch.no_grad():
                Y = Yof(th); v = (Ks * Y.t()).sum(1); cur = []
                for j, X in enumerate(blk): tv, ti = torch.topk(X @ Y, T, dim=0); v = v + w[j] * tv[0]; cur.append(X[ti.t()])
                g = v < best; best = torch.where(g, v, best); bY = torch.where(g[None, :], Y, bY)
                KA = torch.cat([x for j, c in enumerate(cur) for x in ((prev[j], c) if prev else (c,))], 1); sz = [T * (2 if prev else 1)] * len(blk); prev = cur
            if prof is not None: sync(); prof[0] += time.time() - t
            if i == it: break
        f = i / max(1, it - 1); tau = tau0 * (tau1 / tau0) ** f; opt.param_groups[0]['lr'] = lr0 * (lr1 / lr0) ** f
        opt.zero_grad(); Yt = Yof(th).t(); s = torch.bmm(KA, Yt[:, :, None]).squeeze(-1) / tau
        v = (Ks * Yt).sum(1) + sum(q * tau * torch.logsumexp(x, 1) for q, x in zip(w, s.split(sz, 1))); v.sum().backward(); opt.step()
    return best.cpu().numpy(), bY[:A].t().double().cpu().numpy()
fix = np.stack([ta[:512], tb[:512]], 1); _, Yw = warm_g(fix, BL, W, bank); th = logits(Yw); solve_g(fix, BL, W, it=3, th0=th); solve_u(fix, KB, W, 3, th0=th)
for nm, f in (('full  T64', lambda: solve_g(fix, BL, W, it=400, th0=th)), ('undom T64', lambda: solve_u(fix, KB, W, 400, th0=th)), ('undom T32', lambda: solve_u(fix, KB, W, 400, T=32, th0=th)), ('undom T32 R5', lambda: solve_u(fix, KB, W, 400, T=32, R=5, th0=th))):
    t = time.time(); v, Y = f(); print('%-13s 400 it %.2fs med v %.4f valid %d' % (nm, time.time() - t, np.median(v), (v < 1).sum()), flush=True)
p = [0.]; t = time.time(); solve_u(fix, KB, W, 400, th0=th, prof=p); print('profile undom T64: refresh %.2fs of %.2fs' % (p[0], time.time() - t))

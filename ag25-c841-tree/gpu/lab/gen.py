"""General active-set solver: any number of fixed boxes per task and any free blocks. Extends lab.active (same method)."""
from lab import *
def solve_g(fix, blocks, wts, it, R=10, T=64, lr0=.05, lr1=.004, tau0=3e-3, tau1=1e-4, th0=None, keep=2):
    """fix: B x f box ids; blocks: list of index tensors or None (= all boxes); wts: multiplicities. Returns best true v, Y (B x A)."""
    fx = torch.tensor(np.asarray(fix), device=D); B = len(fx); th = (torch.zeros(AP, B, device=D) if th0 is None else th0.clone()).requires_grad_(True)
    opt = torch.optim.Adam([th], lr=lr0); Ks = K[fx].sum(1); hist = [[] for _ in blocks]; best = torch.full((B,), 99., device=D); bY = torch.zeros(AP, B, device=D)
    for i in range(it + 1):
        if i % R == 0 or i == it:
            with torch.no_grad():
                Y = Yof(th); S = K @ Y; v = (Ks * Y.t()).sum(1); idx = []
                for j, bl in enumerate(blocks):
                    tv, ti = torch.topk(S if bl is None else S[bl], T, dim=0); v = v + wts[j] * tv[0]
                    hist[j] = (hist[j] + [ti if bl is None else bl[ti]])[-keep:]; idx.append(torch.cat(hist[j]))
                g = v < best; best = torch.where(g, v, best); bY = torch.where(g[None, :], Y, bY); sz = [len(x) for x in idx]; KA = K[torch.cat(idx).t()]
            if i == it: break
        f = i / max(1, it - 1); tau = tau0 * (tau1 / tau0) ** f; opt.param_groups[0]['lr'] = lr0 * (lr1 / lr0) ** f
        opt.zero_grad(); Yt = Yof(th).t(); s = torch.bmm(KA, Yt[:, :, None]).squeeze(-1) / tau
        v = (Ks * Yt).sum(1) + sum(w * tau * torch.logsumexp(x, 1) for w, x in zip(wts, s.split(sz, 1))); v.sum().backward(); opt.step()
    return best.cpu().numpy(), bY[:A].t().double().cpu().numpy()
def warm_g(fix, blocks, wts, bank):
    fx = torch.tensor(np.asarray(fix), device=D); V = []
    for i in range(0, len(bank), 512):
        S = K @ bank[i:i + 512].t(); V.append(S[fx].sum(1) + sum(w * (S if b is None else S[b]).max(0).values for w, b in zip(wts, blocks))[None, :])
    v, j = torch.cat(V, 1).min(1); return v, bank[j].t()
def ints(Y): F = np.zeros((len(Y), NY)); F[:, act] = Y; return np.floor(F * 1e6).astype(np.int64)

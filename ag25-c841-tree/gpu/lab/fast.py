"""solve_f: active-set solver over undominated boxes with a hand-derived gradient and in-place Adam (same method as gen.solve_g)."""
from gen import *
_u = np.load('gpu/lab/undom.npz'); KB = [K[torch.tensor(_u['b%d' % i], device=D)] for i in range(4)]      # blocks MB2, MB3, MB4, all
@torch.no_grad()
def solve_f(fix, blk, w, it, R=10, T=64, lr0=.05, lr1=.004, tau0=3e-3, tau1=1e-4, th0=None):
    fx = torch.tensor(np.asarray(fix), device=D); B = len(fx); th = th0.t().contiguous().clone(); th[:, ~msk] = -1e30
    Ks = K[fx].sum(1); prev = None; best = torch.full((B,), 99., device=D); bY = torch.zeros(B, AP, device=D); ind = 1 / nd
    m = torch.zeros_like(th); s2 = torch.zeros_like(th); m_ = msk.float()
    for i in range(it + 1):
        Z = torch.softmax(th, 1); Y = Z * ind
        if i % R == 0 or i == it:
            v = (Ks * Y).sum(1); cur = []; Yt = Y.t()
            for j, X in enumerate(blk): tv, ti = torch.topk(X @ Yt, T, dim=0); v = v + w[j] * tv[0]; cur.append(X[ti.t()])
            g = v < best; best = torch.where(g, v, best); bY = torch.where(g[:, None], Y, bY)
            KA = torch.cat([x for j, c in enumerate(cur) for x in ((prev[j], c) if prev else (c,))], 1); KT = KA.transpose(1, 2).contiguous(); q = T * (2 if prev else 1); prev = cur
            ww = torch.tensor(w, dtype=torch.float32, device=D)[None, :, None]
        if i == it: break
        f = i / max(1, it - 1); tau = tau0 * (tau1 / tau0) ** f; lr = lr0 * (lr1 / lr0) ** f
        s = torch.bmm(KA, Y[:, :, None]).view(B, len(blk), q); P = (torch.softmax(s / tau, 2) * ww).view(B, -1, 1)
        gZ = (Ks + torch.bmm(KT, P).squeeze(2)) * ind; g = Z * (gZ - (Z * gZ).sum(1, keepdim=True)) * m_
        m.mul_(.9).add_(g, alpha=.1); s2.mul_(.999).addcmul_(g, g, value=.001)
        th.addcdiv_(m, (s2 / (1 - .999 ** (i + 1))).sqrt_().add_(1e-8), value=-lr / (1 - .9 ** (i + 1)))
    return best.cpu().numpy(), bY[:, :A].double().cpu().numpy()

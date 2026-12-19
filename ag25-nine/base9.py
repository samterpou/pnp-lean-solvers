"""og-e5a81bdc4ec2 (n = 20, nine boxes, five neutral) of og-940f9b6dfc8f: families and H, literal from the statement.
H = free cells minus f A minus f {3,20}. X: closed, 3 in, 20 out, |cols ∩ J3| = 4, |H ∩ f X| = 20.  Y: closed, 20 in,
3 out, |cols ∩ J20| = 3. X-partner P (given X0): closed, 3 in, 20 out, |cols P ∩ J3| <= 4, J3 ⊆ cols X0 ∪ cols P, P ≠ X0.
Y-partner likewise with J20, <= 3. Neutral: closed, 3 and 20 out. Colour classes: each lies in a free rectangle, hence in
some closed box ('any')."""
import numpy as np, scipy.sparse as sp
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
     142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
     538452098, 539017476, 541132296, 545392688]
def free(i, j): return (M[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if free(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
def colmask(S): return sum(1 << j for j in range(30) if S & ZR[j] == S)
bit = lambda s: sum(1 << t for t in s)
def closed(S): return S and colmask(S) and all((not (all(free(p, j) for j in range(30) if colmask(S) >> j & 1))) or (S >> p & 1) for p in range(25))
BOX = sorted(s for s in seen if s and colmask(s))       # closed row sets (FULL has no columns)
CM = [colmask(s) for s in BOX]
A = bit([0, 1, 5, 6, 13, 23]); P320 = bit([3, 20])
fcells = lambda S, C: {(i, j) for i in range(25) if S >> i & 1 for j in range(30) if C >> j & 1}
cover0 = fcells(A, colmask(A)) | fcells(P320, colmask(P320))
H = [(i, j) for i in range(25) for j in range(30) if free(i, j) and (i, j) not in cover0]
HID = {c: k for k, c in enumerate(H)}
J3 = bit([0, 6, 12, 24, 29]); J20 = bit([3, 8, 13, 23, 25])
pc = lambda x: bin(x).count('1')
I, Jx = [], []
for k, (s, c) in enumerate(zip(BOX, CM)):
    for cell in fcells(s, c):
        if cell in HID: I.append(k); Jx.append(HID[cell])
KH = sp.csr_matrix((np.ones(len(I)), (I, Jx)), shape=(len(BOX), len(H)))
gain = np.asarray(KH.sum(1)).ravel()
has3 = np.array([s >> 3 & 1 for s in BOX], bool); has20 = np.array([s >> 20 & 1 for s in BOX], bool)
j3 = np.array([pc(c & J3) for c in CM]); j20 = np.array([pc(c & J20) for c in CM])
Xi = np.where(has3 & ~has20 & (j3 == 4) & (gain == 20))[0]
Yi = np.where(has20 & ~has3 & (j20 == 3))[0]
NEU = np.where(~has3 & ~has20)[0]
P3 = np.where(has3 & ~has20 & (j3 <= 4))[0]; P20 = np.where(has20 & ~has3 & (j20 <= 3))[0]
if __name__ == '__main__':
    print('closed', len(BOX), '|H|', len(H), 'X', len(Xi), 'Y', len(Yi), 'neutral', len(NEU), 'P3', len(P3), 'P20', len(P20))

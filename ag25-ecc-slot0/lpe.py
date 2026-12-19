"""og-da9d986af562 (case: slot zero of shape 6x9) of og-ecc01bdbf17b: LP relaxation per (slot-zero candidate, key).
Fixed: a, b = box{5,13,17,19}, c = box{2,5,x,y}, R0 = the candidate (closed 6x9 with rows 0, 11 and column 7).
R1..R4: closed boxes containing (12,12),(14,24),(17,27),(20,9) resp. (weight 1 each); R5..R10: any closed (weight 6).
Witness: some slot t != 4 contains row 5 and column 22.  Coverage of every zero; row and column counts >= 3.
Usage: python lpe.py [cand_index key_index]"""
import sys, json, numpy as np, scipy.sparse as sp, highspy
M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def z(i, j): return (M[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
def cols(S): return [j for j in range(30) if S & ZR[j] == S]
rows = lambda s: [i for i in range(25) if s >> i & 1]
bit = lambda s: sum(1 << t for t in s)
def box(S): s = bit(S); return (rows(s), cols(s))
BOX = [(rows(s), cols(s)) for s in sorted(seen) if s and cols(s)]
a = ([0,1,5,6,13,23], [2,4,7,8,12,19,23,24,28]); b = box([5,13,17,19])
KEYS = [4,8,18,19,29,36,41,44,119,124,183,184,191,209,215,216,219,224,236,249,266,272,274,293,294,298,316,322,394,396,399,418,421,422,472,474,574,599]
CAND = [B for B in BOX if len(B[0]) == 6 and len(B[1]) == 9 and 0 in B[0] and 11 in B[0] and 7 in B[1]]
assert len(CAND) == 26, len(CAND)
ZEROS = [(i, j) for i in range(25) for j in range(30) if z(i, j)]
PIN = [(12, 12), (14, 24), (17, 27), (20, 9)]
nb = len(BOX)
inb = lambda B, c: c[0] in B[0] and c[1] in B[1]
# variable blocks: for slots 1..4 boxes containing their pin; block 5 = all boxes (weight 6)
blocks = [[k for k, B in enumerate(BOX) if inb(B, p)] for p in PIN] + [list(range(nb))]
def solve(ci, ki):
    x, y = divmod(KEYS[ki], 25)
    c = box([2, 5, x, y]); R0 = CAND[ci]
    fixed = [a, b, c, R0]
    cells = [cl for cl in ZEROS if not any(inb(F, cl) for F in fixed)]
    cid = {cl: t for t, cl in enumerate(cells)}
    var = [(t, k) for t, bl in enumerate(blocks) for k in bl]
    nv = len(var)
    I, J = [], []
    nR = len(cells) + 25 + 30 + 5 + 1
    for v, (t, k) in enumerate(var):
        rs, cs = BOX[k]
        for i in rs:
            for j in cs:
                if (i, j) in cid: I.append(cid[(i, j)]); J.append(v)
            I.append(len(cells) + i); J.append(v)
        for j in cs: I.append(len(cells) + 25 + j); J.append(v)
        I.append(len(cells) + 55 + t); J.append(v)
        if t != 3 and 5 in rs and 22 in cs: I.append(nR - 1); J.append(v)     # witness (slot 4 = block index 3 excluded)
    A = sp.csc_matrix((np.ones(len(I)), (I, J)), shape=(nR, nv))
    lo = [1] * len(cells) + [3 - sum(i in F[0] for F in fixed) for i in range(25)] + [3 - sum(j in F[1] for F in fixed) for j in range(30)] + [1, 1, 1, 1, 6]
    wit_fixed = any(5 in F[0] and 22 in F[1] for F in [R0])
    lo.append(0 if wit_fixed else 1)
    hi = [highspy.kHighsInf] * (len(cells) + 55) + [1, 1, 1, 1, 6, highspy.kHighsInf]
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 2)
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = nR
    lp.col_cost_ = np.zeros(nv); lp.col_lower_ = np.zeros(nv); lp.col_upper_ = np.full(nv, highspy.kHighsInf)
    lp.row_lower_ = np.array(lo, float); lp.row_upper_ = np.array(hi, float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices; lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    return h.modelStatusToString(h.getModelStatus()), len(cells)
if __name__ == '__main__':
    ci, ki = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 0)
    print('blocks', [len(b) for b in blocks]); print(ci, ki, solve(ci, ki))

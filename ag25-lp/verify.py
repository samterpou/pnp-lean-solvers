"""Independent replay of the exact certificates in the U table (og-1353100f1dde).

Rebuilds the model from payload.spec without importing the generator, then for each record:
  1. solves the recorded basis exactly (tight rows = equalities, basis boxes = unknowns) -> rational w and duals y;
  2. checks w >= 0, sum w = 12, sum area*w = s+526, every cover floor and row floor, exactly;
  3. checks y <= 0 on all inequality rows and reduced cost <= 0 on EVERY usable box, exactly (integer arithmetic);
  4. checks primal value == dual bound == recorded exact value, and U = floor.
Usage: python verify.py table.jsonl [N]     (N = check only every N-th record; default all)
Needs python-flint (pip install python-flint).
"""
import sys, json
from fractions import Fraction as Fr
from math import lcm
import flint

def z(i, j):
    x, y = divmod(i, 5)
    return (y != ((j // 5) * x + j % 5) % 5) if j < 25 else (x != j - 25)
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
def C(S): return [j for j in range(30) if S & ZR[j] == S]
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
BOX = []
for S in sorted(seen):
    c = C(S); cl = FULL
    for j in c: cl &= ZR[j]
    if c and 25 not in c and cl == S: BOX.append((S, c))
assert len(BOX) == 281920
CELLS = [(i, j) for i in range(25) for j in range(30) if j != 25 and z(i, j)]
CID = {c: k for k, c in enumerate(CELLS)}
OPEN = [(0, 1, 5, 7, 21, 24), (0, 5, 6, 13, 14, 19)]
FLOOR = [2 if z(i, 25) else 3 for i in range(25)]
NR = 2 + len(CELLS) + 25
def col(b):
    """rows touched by box b: 0 (sum), 1 (area, value), 2+cell, 2+580+row"""
    S, c = BOX[b]; rows = [i for i in range(25) if S >> i & 1]
    return rows, c
def lows(o, s):
    O = OPEN[o]; Sm = sum(1 << i for i in O); oc = [CID[(i, j)] for i in O for j in C(Sm) if j != 25]
    inO = [0] * len(CELLS)
    for k in oc: inO[k] = 1
    lo = [12, s + 526] + [1 - inO[k] for k in range(len(CELLS))] + [FLOOR[i] - (i in O) for i in range(25)]
    return lo, inO

def check(r):
    o, x0, s = r['o'], r['x0'], r['s']
    bx, tr = r['cert']['basis_boxes'], r['cert']['tight_rows']
    lo, inO = lows(o, s)
    def entry(rw, b):
        rows, c = col(b)
        if rw == 0: return 1
        if rw == 1: return len(rows) * len(c)
        if rw < 2 + len(CELLS):
            i, j = CELLS[rw - 2]; return int(i in rows and j in c)
        return int((rw - 2 - len(CELLS)) in rows)
    cost = lambda b: int(entry(2 + x0, b))
    Mt = flint.fmpq_mat([[entry(rw, b) for b in bx] for rw in tr])
    w = Mt.solve(flint.fmpq_mat([[lo[rw]] for rw in tr]))
    w = [Fr(int(w[k, 0].p), int(w[k, 0].q)) for k in range(len(bx))]
    assert min(w) >= 0
    act = [Fr(0)] * NR
    for k, b in enumerate(bx):
        rows, c = col(b)
        act[0] += w[k]; act[1] += w[k] * len(rows) * len(c)
        for i in rows:
            act[2 + len(CELLS) + i] += w[k]
            for j in c: act[2 + CID[(i, j)]] += w[k]
    assert act[0] == 12 and act[1] == s + 526
    assert all(act[rw] >= lo[rw] for rw in range(2, NR))
    val = sum(w[k] * cost(b) for k, b in enumerate(bx)) + inO[x0] - 1
    yt = Mt.transpose().solve(flint.fmpq_mat([[cost(b)] for b in bx]))
    y = [Fr(0)] * NR
    for k, rw in enumerate(tr): y[rw] = Fr(int(yt[k, 0].p), int(yt[k, 0].q))
    assert all(y[rw] <= 0 for rw in range(2, NR))
    D = lcm(*[v.denominator for v in y if v != 0])
    Y = [int(v * D) for v in y]          # exact integers
    for b in range(len(BOX)):            # reduced cost * D <= 0 on every usable box
        rows, c = col(b)
        t = Y[0] + Y[1] * len(rows) * len(c)
        for i in rows:
            t += Y[2 + len(CELLS) + i]
            for j in c: t += Y[2 + CID[(i, j)]]
        assert cost(b) * D - t <= 0, ('dual', b)
    dual = sum(y[rw] * lo[rw] for rw in range(NR)) + inO[x0] - 1
    assert dual == val == Fr(r['exact']), 'value'
    assert r['U'] == val.numerator // val.denominator
    return True

if __name__ == '__main__':
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    n = 0
    import gzip
    src = gzip.open(sys.argv[1], "rt") if sys.argv[1].endswith(".gz") else open(sys.argv[1])
    for k, line in enumerate(src):
        if k % step: continue
        r = json.loads(line); check(r); n += 1
        print('ok', r['o'], r['cell'], r['s'], r['U'], flush=True)
    print('verified', n, 'records')

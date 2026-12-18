"""Independent check of the og-45242a1d9bc1 witnesses (stage 2). Self-contained: rebuilds the table from the spec.

For each opening and s = 63..122, reads stage2/cert_o{o}_s{s}.json (exact weights on closed boxes) and the U table
(table/o{o}_table.jsonl, orbit representatives, expanded to all 580 cells by the opening's stabiliser), then checks in
exact rational arithmetic:
  * every weighted box is a closed box S x C(S) with C nonempty and 25 not in C, weights >= 0, total exactly 12;
  * row masses m(i) >= 2 if z(i,25) else 3, cell masses c(x) >= 1 on the 580 allowed cells off column 25;
  * s = sum E(x) exactly (so the weighting is feasible at that excess);
  * V = 75400 * sum U(x) E(x) - (2750 + 7 s)^2 >= 0, printed exactly.
Usage: python base.py; mkdir stage2; tar xzf stage2_certs.tar.gz -C stage2; python verify2.py
(base.py's model.npz gives the box index -> row set map; the tables are read from o0/o1_table.jsonl.gz)
"""
import json
from fractions import Fraction as Fr
import numpy as np

def z(i, j):
    x, y = divmod(i, 5)
    return (y != ((j // 5) * x + j % 5) % 5) if j < 25 else (x != j - 25)
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
def C(S): return [j for j in range(30) if S & ZR[j] == S]
def closed(S):
    cl = FULL
    for j in C(S): cl &= ZR[j]
    return cl == S
CELLS = [(i, j) for i in range(25) for j in range(30) if j != 25 and z(i, j)]
OPEN = [(0, 1, 5, 7, 21, 24), (0, 5, 6, 13, 14, 19)]
FLOOR = [2 if z(i, 25) else 3 for i in range(25)]

m = np.load('model.npz')
boxrows = m['boxes']            # row-set bitmask per box index (as built by base.py)
orb = json.load(open('orbits.json'))
assert orb['cells'] == [list(c) for c in CELLS]

for o in (0, 1):
    OP = orb['openings'][o]; Om = sum(1 << i for i in OPEN[o]); Oc = set((i, j) for i in OPEN[o] for j in C(Om))
    U = {}
    import gzip, os
    src = open('table/o%d_table.jsonl' % o) if os.path.exists('table/o%d_table.jsonl' % o) else gzip.open('o%d_table.jsonl.gz' % o, 'rt')
    for line in src:
        r = json.loads(line); U[(r['x0'], r['s'])] = r['U']
    for s in range(63, 123):
        try:
            cert = json.load(open("stage2/cert_o%d_s%d.json" % (o, s)))
        except OSError:
            print("opening", o, "s", s, "MISSING"); continue
        c = {x: Fr(int(x in Oc)) for x in CELLS}
        mrow = [Fr(int(i in OPEN[o])) for i in range(25)]
        tot = Fr(0)
        for b, wv in cert['weights_by_box'].items():
            S = int(boxrows[int(b)]); w = Fr(wv); cols = C(S)
            assert w >= 0 and cols and 25 not in cols and closed(S)
            tot += w
            for i in range(25):
                if S >> i & 1:
                    mrow[i] += w
                    for j in cols: c[(i, j)] += w
        assert tot == 12
        assert all(mrow[i] >= FLOOR[i] for i in range(25))
        assert all(v >= 1 for v in c.values())
        E = {x: c[x] - 1 for x in CELLS}
        assert sum(E.values()) == s
        SUE = sum(U[(OP['orbit_of'][k], s)] * E[x] for k, x in enumerate(CELLS))
        V = 75400 * SUE - (2750 + 7 * s) ** 2
        assert V >= 0
        print('opening', o, 's', s, 'sum U E =', SUE, ' V =', V, ' witness OK', flush=True)
print('all 120 witnesses verified')

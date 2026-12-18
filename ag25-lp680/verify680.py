"""Independent check of the og-a60423b1f5b5 witnesses (does not import lp680.py).

For every record (representative, placement) with t* >= 1, rebuilds the needed boxes from their row sets and checks,
in exact rational arithmetic:
  * the fixed representative is a closed box of area 54 (6 x 9);
  * every weighted box is closed (S = rows allowed on all of C(S), C(S) nonempty) and obeys its slot's rule:
    slot0: row 1 in, rows 0 and 3 out, area > 48; slot1: at most 8 rows; mix40: area 40 (and at most 8 rows when the
    mixture sits in slot 1); free: any closed box;
  * each slot mixture has total weight 1 (the pooled free slots: their count), all weights >= 0;
  * total area = 54 + sum of weight x area = 680 exactly;
  * every one of the 600 zeros has coverage [x in rep] + sum of weights of boxes containing it >= 1.
Box ids in the records index the sorted list of closed boxes (rebuilt here the same way: sorted row masks).
Usage: python verify680.py out/*.jsonl
"""
import sys, json, glob
from fractions import Fraction as Fr

M_ = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
      142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
      538452098, 539017476, 541132296, 545392688]
def z(i, j): return (M_[i] >> j) & 1 == 0
ZR = [sum(1 << i for i in range(25) if z(i, j)) for j in range(30)]
FULL = (1 << 25) - 1
def cols(S): return [j for j in range(30) if S & ZR[j] == S]
def closed(S):
    c = cols(S)
    if not S or not c: return False
    cl = FULL
    for j in c: cl &= ZR[j]
    return cl == S
seen = {FULL}; fr = [FULL]
while fr:
    fr = [u for u in {s & q for s in fr for q in ZR} if u not in seen and not seen.add(u)]
BOXS = [S for S in sorted(seen) if S and cols(S) and closed(S)]
ZEROS = [(i, j) for i in range(25) for j in range(30) if z(i, j)]
assert len(ZEROS) == 600
rows_of = lambda S: [i for i in range(25) if S >> i & 1]

n = feas = 0
for f in sys.argv[1:]:
    import gzip
    for line in (gzip.open(f, "rt") if f.endswith(".gz") else open(f)):
        r = json.loads(line)
        if r.get('status') != 'ok' or not r.get('feasible'): continue
        rep = sum(1 << int(t) for t in r['rows'].split('.'))
        assert closed(rep) and len(rows_of(rep)) * len(cols(rep)) == 54 and BOXS[r['box']] == rep
        names = [g[0] for g in r['groups']]; wt = {g[0]: Fr(g[1]) for g in r['groups']}
        tot = {g: Fr(0) for g in names}; areasum = Fr(54)
        cov = {x: Fr(int(x[0] in rows_of(rep) and x[1] in cols(rep))) for x in ZEROS}
        mix_in_one = r['case'][1] == 'one'
        for g, b, w in r['weights']:
            S = BOXS[b]; w = Fr(w); name = names[g]
            R, C = rows_of(S), cols(S); a = len(R) * len(C)
            assert w >= 0 and closed(S)
            if name == 'slot0': assert 1 in R and 0 not in R and 3 not in R and a > 48
            if name == 'slot1': assert len(R) <= 8
            if name.startswith('mix'): assert a == 40 and (len(R) <= 8 or not mix_in_one)
            tot[name] += w; areasum += w * a
            for i in R:
                for j in C: cov[(i, j)] += w
        assert all(tot[g] == wt[g] for g in names), tot
        assert areasum == 680
        mc = min(cov.values()); assert mc >= 1
        n += 1
        print('rep', r['rep'], r['rows'], 'placement', '/'.join(r['case']), ': witness OK, min coverage', float(mc), flush=True)
print('verified', n, 'witnesses')

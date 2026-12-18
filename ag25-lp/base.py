"""Model for og-1353100f1dde / og-45242a1d9bc1, built literally from payload.spec.

Rows i = 5x+y (x,y in 0..4); columns j in 0..29.
z(i,j): y != (floor(j/5)*x + j mod 5) mod 5 when j < 25;  x != j-25 when j >= 25.
C(S) = columns allowed on every row of S; S closed iff S = rows allowed on every column of C(S).
Usable boxes: closed S with C(S) nonempty and 25 not in C(S).
Cells: allowed (i,j) with j != 25.  Openings: Box({0,1,5,7,21,24}), Box({0,5,6,13,14,19}).
Writes model.npz (boxes, incidence) and orbits.json (cell orbits under the opening stabiliser).
"""
import numpy as np, scipy.sparse as sp, json, itertools, sys

def z(i, j):
    x, y = divmod(i, 5)
    return (y != ((j // 5) * x + j % 5) % 5) if j < 25 else (x != j - 25)

ROWS, COLS = range(25), range(30)
ZR = [sum(1 << i for i in ROWS if z(i, j)) for j in COLS]           # rows allowed on column j
FULL = (1 << 25) - 1
def cols_of(S):
    return [j for j in COLS if S & ZR[j] == S]
def closure_rows(S):
    r = FULL
    for j in cols_of(S): r &= ZR[j]
    return r

def closed_sets():
    seen = {FULL}; fr = [FULL]
    while fr:
        nf = []
        for s in fr:
            for zr in ZR:
                u = s & zr
                if u not in seen: seen.add(u); nf.append(u)
        fr = nf
    return seen

CELLS = [(i, j) for i in ROWS for j in COLS if j != 25 and z(i, j)]
CID = {c: k for k, c in enumerate(CELLS)}
OPEN = [sum(1 << i for i in (0, 1, 5, 7, 21, 24)), sum(1 << i for i in (0, 5, 6, 13, 14, 19))]
FLOOR = [2 if z(i, 25) else 3 for i in ROWS]

def affine_group():
    """(x,y) -> (a x, b x + c y + d), a,c != 0: preserves z and fixes column 25 (as in the thread)."""
    G = []
    for a, b, c, d in itertools.product(range(1, 5), range(5), range(1, 5), range(5)):
        rp = []
        for i in ROWS:
            x, y = divmod(i, 5)
            rp.append(5 * ((a * x) % 5) + (b * x + c * y + d) % 5)
        # induced column map: find the unique column permutation preserving z
        cp = []
        for j in COLS:
            img = [jj for jj in COLS if all(z(i, j) == z(rp[i], jj) for i in ROWS)]
            assert len(img) == 1, (a, b, c, d, j, img)
            cp.append(img[0])
        assert cp[25] == 25
        G.append((rp, cp))
    return G

def build():
    cs = closed_sets()
    boxes = []
    for S in cs:
        C = cols_of(S)
        if C and 25 not in C and closure_rows(S) == S:
            boxes.append(S)
    boxes.sort()
    nb = len(boxes)
    # cell incidence (nb x 580) and row incidence (nb x 25)
    ci, cj, ri, rj, area = [], [], [], [], []
    for b, S in enumerate(boxes):
        C = cols_of(S); rows = [i for i in ROWS if S >> i & 1]
        for i in rows:
            ri.append(b); rj.append(i)
            for j in C:
                ci.append(b); cj.append(CID[(i, j)])
        area.append(len(rows) * len(C))
    Ac = sp.csr_matrix((np.ones(len(ci), np.int8), (ci, cj)), shape=(nb, len(CELLS)))
    Ar = sp.csr_matrix((np.ones(len(ri), np.int8), (ri, rj)), shape=(nb, 25))
    np.savez_compressed('model.npz', boxes=np.array(boxes, dtype=np.int64), area=np.array(area),
                        Ac_data=Ac.indices, Ac_ptr=Ac.indptr, Ar_data=Ar.indices, Ar_ptr=Ar.indptr)
    # opening data
    G = affine_group()
    info = {'nboxes': nb, 'ncells': len(CELLS), 'cells': CELLS, 'floor': FLOOR, 'openings': []}
    for O in OPEN:
        OC = cols_of(O)
        ocells = [CID[(i, j)] for i in ROWS if O >> i & 1 for j in OC if j != 25]
        stab = [g for g in G if sum(1 << g[0][i] for i in ROWS if O >> i & 1) == O]
        orb = {}; reps = []
        for k, (i, j) in enumerate(CELLS):
            if k in orb: continue
            reps.append(k)
            for rp, cp in stab:
                orb[CID[(rp[i], cp[j])]] = k
        info['openings'].append({'rows': O, 'cols': OC, 'cells': ocells, 'stab': len(stab), 'reps': reps,
                                 'orbit_of': [orb[k] for k in range(len(CELLS))]})
        print('opening', bin(O), 'cols', OC, 'ncells', len(ocells), 'stab', len(stab), 'orbits', len(reps))
    json.dump(info, open('orbits.json', 'w'))
    print(nb, 'boxes;', len(CELLS), 'cells; areas', sorted(set(area))[-6:])

def load():
    d = np.load('model.npz'); info = json.load(open('orbits.json'))
    nb, nc = info['nboxes'], info['ncells']
    Ac = sp.csr_matrix((np.ones(len(d['Ac_data'])), d['Ac_data'], d['Ac_ptr']), shape=(nb, nc))
    Ar = sp.csr_matrix((np.ones(len(d['Ar_data'])), d['Ar_data'], d['Ar_ptr']), shape=(nb, 25))
    return d['boxes'], d['area'], Ac, Ar, info

if __name__ == '__main__':
    build()

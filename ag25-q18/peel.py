"""og-9b47f7e69cdc, step 3 (per {X,Y} group): partition the group's unordered triples into tables by peeling.
S = remaining triples; solve max sum_T min(pay_T, CAP) over S; if every pay reaches CAP, one table pays all of S
(checked with its INTEGER floor: pay > 655350); otherwise drop the lowest-paying ~15% of S back to the pool and resolve.
Usage: python peel.py GROUP_INDEX [CAP]"""
import json, sys, numpy as np
from collections import defaultdict
import paylp as P
gi = int(sys.argv[1]); CAP = float(sys.argv[2]) if len(sys.argv) > 2 else 10.02
d = json.load(open('triples.json'))
U, seen = [], set()
for X, Y, Z in (tuple(map(tuple, t)) for t in d['triples']):
    k = (min(X, Y), max(X, Y), Z)
    if k not in seen: seen.add(k); U.append(k)
g = defaultdict(list)
for t in U: g[(t[0], t[1])].append(t)
keys = sorted(g); grp = g[keys[gi]]
objs = {t: P.pay_vector(t) for t in grp}
pool = list(grp); tables = []
while pool:
    S = list(pool)
    while True:
        v, x, pays, _ = P.solve([objs[t] for t in S], 'sumcap', cap=CAP)
        W = P.integer_table(x)
        ok = [t for t in S if P.int_pay(W, t) > 655350]
        if len(ok) == len(S) or len(S) == 1:
            break
        order = sorted(range(len(S)), key=lambda k: pays[k])
        drop = max(1, len(S) * 15 // 100)
        S = [S[k] for k in sorted(order[drop:])]
    if not ok:   # single triple: best single table
        v, x, pays, _ = P.solve([objs[S[0]]], 'single'); W = P.integer_table(x); ok = [S[0]]
    paid = [t for t in pool if P.int_pay(W, t) > 655350]      # it may pay more of the pool than S
    tables.append({'group': gi, 'XY': [list(keys[gi][0]), list(keys[gi][1])], 'table': [int(a) for a in W],
                   'paid': [[list(a) for a in t] for t in paid], 'min_int_pay': min(P.int_pay(W, t) for t in paid)})
    pool = [t for t in pool if t not in paid]
    print('group', gi, 'table', len(tables), 'pays', len(paid), 'left', len(pool), flush=True)
json.dump(tables, open('peel_g%d.json' % gi, 'w'))
print('group', gi, 'done:', len(tables), 'tables for', len(grp), 'unordered triples')

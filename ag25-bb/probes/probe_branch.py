"""Probe for piece 1350705a871e: B = {1,6,18,19}; R4 must contain mark (17,27) and have area >= 54. For each such
candidate, fix it and compute the LP bound with the other 5 mark slots + 6 free. Report how many branches have bound < 1."""
import numpy as np, engine, json, sys
base = {"fixed": [[[0,1,5,6,13,23],[2,4,7,8,12,19,23,24,28]], [1,6,18,19]], "cells": "all", "row_need": 3, "col_need": 3}
P0 = engine.Problem(dict(base, slots=[{"name": "f", "mult": 1}]))
cand = [(sorted(r), sorted(c)) for r, c in P0.BOX if 17 in r and 27 in c and len(r) * len(c) >= 54]
print('R4 candidates', len(cand), flush=True)
res = []
for k, (r, c) in enumerate(cand):
    spec = dict(base, fixed=base['fixed'] + [[r, c]],
                slots=[{"name":"R0","contains":[2,18]},{"name":"R1","contains":[11,7]},{"name":"R2","contains":[12,12]},
                       {"name":"R3","contains":[14,24]},{"name":"R5","contains":[20,9]},{"name":"free","mult":6}])
    P = engine.Problem(spec); v, Yv = P.dual([(f, m) for _, f, m in P.slots]); res.append(v)
    print(k, r, len(c), 'LP %.4f' % v, flush=True)
print('branches', len(res), 'with LP < 1:', sum(v < 1 for v in res), 'max', max(res) if res else None)

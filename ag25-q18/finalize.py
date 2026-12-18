"""og-9b47f7e69cdc, step 4: pool the peeled tables, check every table EXACTLY against all closed row sets (integer
arithmetic), compute the integer pay of every table on every one of the 326 ordered triples, and pick a minimum
subset that pays all of them (exact set cover by OR-tools CP-SAT). Writes menu.json and assignment.csv."""
import json, numpy as np
import paylp as P
from ortools.sat.python import cp_model
d = json.load(open('triples.json'))
T = [tuple(map(tuple, t)) for t in d['triples']]
tabs = [np.array(t['table'], dtype=np.int64) for g in range(5) for t in json.load(open('peel_g%d.json' % g))]
ok = [P.check_table_exact(W) for W in tabs]
print('tables', len(tabs), 'exactly feasible:', sum(ok))
pay = np.array([[P.int_pay(W, t) for t in T] for W in tabs])
good = pay > 655350
print('every triple paid by some table:', bool(good.any(0).all()))
m = cp_model.CpModel(); x = [m.NewBoolVar('x%d' % k) for k in range(len(tabs))]
for j in range(len(T)): m.AddBoolOr([x[k] for k in range(len(tabs)) if good[k, j] and ok[k]])
m.Minimize(sum(x)); s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 120
st = s.Solve(m); pick = [k for k in range(len(tabs)) if s.Value(x[k])]
print('min subset of these tables:', len(pick), s.StatusName(st))
assign = {}
for j, t in enumerate(T):
    k = max(pick, key=lambda k: pay[k, j]); assign[j] = k
json.dump({'cells': P.CELLS, 'r_index': 'entries %d..%d of each table are r_0..r_24' % (len(P.CELLS), len(P.CELLS) + 24),
           'tables': {str(k): tabs[k].tolist() for k in pick},
           'assignment': [{'X': list(t[0]), 'Y': list(t[1]), 'Z': list(t[2]), 'table': assign[j],
                           'int_pay': int(pay[assign[j], j])} for j, t in enumerate(T)]}, open('menu.json', 'w'))
with open('assignment.csv', 'w') as f:
    f.write('X,Y,Z,table,int_pay\n')
    for j, t in enumerate(T):
        f.write('%s,%s,%s,%d,%d\n' % (' '.join(map(str, t[0])), ' '.join(map(str, t[1])), ' '.join(map(str, t[2])), assign[j], pay[assign[j], j]))
print('min assigned pay', min(int(pay[assign[j], j]) for j in range(len(T))), '(threshold 655350)')

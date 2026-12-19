"""Orbit tools for AG25 rows: the 12000 automorphisms (group.json from autos.py) acting on cells, row sets and
closed boxes; stabilizers of a setup; orbit representatives of a candidate list."""
import json, os
G = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'group.json')))
def act_rows(g, S): return frozenset(g[0][i] for i in S)
def act_cols(g, C): return frozenset(g[1][j] for j in C)
def act_cell(g, c): return (g[0][c[0]], g[1][c[1]])
def act_box(g, B): return (act_rows(g, B[0]), act_cols(g, B[1]))
def stabilizer(rowsets=(), cells=(), cellsets=(), boxes=(), group=None):
    """elements fixing each given row set, each cell, each set of cells (setwise) and each box"""
    out = []
    for g in (group or G):
        if all(act_rows(g, S) == frozenset(S) for S in rowsets) and all(act_cell(g, c) == tuple(c) for c in cells) \
           and all(frozenset(act_cell(g, c) for c in cs) == frozenset(map(tuple, cs)) for cs in cellsets) \
           and all(act_box(g, (frozenset(B[0]), frozenset(B[1]))) == (frozenset(B[0]), frozenset(B[1])) for B in boxes):
            out.append(g)
    return out
def orbit_reps(items, H, act):
    """items: hashable list; returns {rep: [members]} for the action act(g, item) of subgroup H"""
    seen = {}; reps = {}
    S = set(items)
    for x in items:
        if x in seen: continue
        orb = {act(g, x) for g in H}
        for y in orb:
            if y in S: seen[y] = x
        reps[x] = sorted(y for y in orb if y in S)
    return reps

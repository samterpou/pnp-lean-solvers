"""Engine side: rewrite hard pairs and depth-3 certificates with boxes named by CONTENT (row mask, col mask), so the
independent checker never relies on the engine's box numbering. Writes tree_hard.jsonl and tree_d3.jsonl."""
import json, sys
sys.path.insert(0, '../ecc'); from lpe import BOX
name = lambda k: [sum(1 << i for i in BOX[k][0]), sum(1 << j for j in BOX[k][1])]
with open('tree_hard.jsonl', 'w') as f:
    for h in map(json.loads, open('hard.jsonl')): f.write(json.dumps({'b0': name(h['k0']), 'b1': name(h['k1'])}) + '\n')
with open('tree_d3.jsonl', 'w') as f:
    for c in map(json.loads, open('certs3.jsonl')): f.write(json.dumps({'b0': name(c['k0']), 'b1': name(c['k1']), 'Y': c['Y']}) + '\n')
h4 = sum(1 for _ in open('hard4.jsonl')) if __import__('os').path.exists('hard4.jsonl') else 0
print('exported', sum(1 for _ in open('tree_hard.jsonl')), 'hard pairs,', sum(1 for _ in open('tree_d3.jsonl')), 'depth-3 certs; hard4 =', h4)

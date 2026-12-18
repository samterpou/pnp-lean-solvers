"""exact per-class pay LP optimum for the 82 class representatives: python run_classes.py K N  (classes k with k % N == K)"""
import sys, json
import paylp as P
K, N = int(sys.argv[1]), int(sys.argv[2])
d = json.load(open('triples.json'))
fo = open('classes_%d.jsonl' % K, 'a')
for k, c in enumerate(d['classes']):
    if k % N != K: continue
    t = (c['X'], c['Y'], c['Z'])
    v, x, p, info = P.solve([P.pay_vector(t)], 'single', exact=True)
    W = P.integer_table(x)
    fo.write(json.dumps({'class': k, 'X': c['X'], 'Y': c['Y'], 'Z': c['Z'], 'case': c['case'], 'size': c['size'],
                         'lp_float': v, 'exact': info, 'int_pay': P.int_pay(W, t)}) + '\n'); fo.flush()
    print(k, v, info['status'], flush=True)

"""Finish watcher for og-c841bc0b6125. Every 5 min: when pairs3.log ends with DONE (no pairs3 running) and every pair in hard.jsonl
is in done3.jsonl, it stops hard3p (HARD3_STOP), runs export_tree.py, then the independent check with 14 shards into check_final.log.
Writes TREE_CHECKED (pass) or TREE_CHECK_FAILED. If hard4.jsonl is non-empty it writes NEED_DEPTH4 and stops (depth 4 needed).
Outward steps (og take / publish / hand-in) are left to the operator."""
import os, json, time, subprocess, sys, psutil
def engine_running():
    for p in psutil.process_iter():
        try: a = p.cmdline()
        except Exception: continue
        if len(a) >= 2 and a[1] == 'pairs3.py':
            try:
                if p.cwd().endswith('c841'): return True
            except Exception: return True
    return False
def log(m): open('finish_watch.log', 'a').write(time.strftime('%Y-%m-%d %H:%M:%S ') + m + '\n')
log('watcher start')
while True:
    try:
        tail = open('pairs3.log').read().splitlines()[-3:]
        done_engine = any(l.strip() == 'DONE' for l in tail) and not engine_running()
        hard = {(h['k0'], h['k1']) for h in map(json.loads, open('hard.jsonl'))}
        d3 = {(d['k0'], d['k1']) for d in map(json.loads, open('done3.jsonl'))}
        h4 = sum(1 for _ in open('hard4.jsonl')) if os.path.exists('hard4.jsonl') else 0
        if h4:
            open('NEED_DEPTH4', 'w').write('%d entries\n' % h4); log('hard4 non-empty: %d; stopping' % h4); break
        if done_engine and hard <= d3:
            log('engine DONE and depth-3 complete (%d pairs); exporting and checking' % len(hard))
            open('HARD3_STOP', 'w').write('finish\n'); open('GPU_STOP', 'w').write('finish\n'); time.sleep(90)
            r = subprocess.run([sys.executable, 'export_tree.py'], capture_output=True, text=True); log('export: ' + r.stdout.strip()[-200:])
            t = time.time()
            with open('check_final.log', 'w') as f:
                r = subprocess.run([sys.executable, '-I', 'check_tree.py'], stdout=f, stderr=subprocess.STDOUT, env=dict(os.environ, CHECK_SHARDS='14'))
            out = open('check_final.log').read(); ok = r.returncode == 0 and 'ALL CASES REFUTED: NO SOLUTION' in out
            open('TREE_CHECKED' if ok else 'TREE_CHECK_FAILED', 'w').write('%.0fs\n' % (time.time() - t)); log('check %s in %.0fs' % ('PASSED' if ok else 'FAILED', time.time() - t)); break
        log('waiting: engine_done=%s hard=%d done3=%d' % (done_engine, len(hard), len(hard & d3)))
    except Exception as e:
        log('error: %r' % e)
    time.sleep(300)

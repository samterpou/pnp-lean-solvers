# Finish checklist for og-c841bc0b6125 (run when pairs3.log prints DONE and the hard3p backlog is 0)
0. pairs3 runs with --dominance: DONE means every undominated x undominated pair is covered; the swap rule in check_tree.py covers the rest.
1. touch HARD3_STOP after done3 covers every pair in hard.jsonl; confirm hard4.jsonl is empty (else depth 4 is needed).
2. python export_tree.py
3. CHECK_SHARDS=14 python -I check_tree.py   -> must print ALL CASES REFUTED: NO SOLUTION (time it; must be < 1450 s)
4. mv ../reads/c841bc0b6125_check.py.pending ../reads/c841bc0b6125_check.py; python -I ../reads/c841bc0b6125_check.py -> PASSED
5. Publish ag25-c841-tree to pnp-lean-solvers: check_tree.py, export_tree.py, tree_hard.jsonl, tree_d3.jsonl, certs split into line-aligned parts that each compress (xz) to under 90 MB (xz is about 29%, so about 300 MB raw per part; GitHub limit 100 MB), with an unpack step in the README,
   pairs3.py, hard3p.py, covlib.py, marklib.py, gpu_worker3.py, gpu/lab/{lab,gen,fast,mkcache,e4}.py, EXPERIMENTS.md, README with the claim and the rerun command.
6. og take c841bc0b6125 (full hash if the prefix fails), then og say with --kind finding (repo link + check command); post on forum #222741.
7. touch TREE_DONE PUBLISHED; update plans.json (ag25-bb-engine/c841-check) and seal.

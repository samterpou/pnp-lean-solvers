# adeg-exact: exact approximate degree of symmetric Boolean functions, with certificates

`adeg.py` finds the ε-approximate degree of a symmetric function exactly, in rational arithmetic, and writes a
certificate that proves the answer. `check_adeg.py` is an independent checker that shares no code with it.

```
python adeg.py OR 1024 --eps 1/3 --out or1024.json     # finds the least d with eps_d <= 1/3, writes certificates
python -I check_adeg.py or1024.json                    # CERTIFIED: 1/3-approximate degree of OR on 1024 bits is exactly 37
python adeg.py MAJ 64 --d 40                           # just eps_40(MAJ_64), exactly
```
Supported functions: `OR`, `AND`, `MAJ`, `PARITY`, `THR:k`, `EXACT:k`, and `list:+1,-1,...` (n+1 values, where +1 means false).

## Method
By Minsky–Papert symmetrization, approximating a symmetric f on the n-cube reduces to approximating its weight
profile F[0..n] on the grid {0..n}. The quantity computed is eps_d = min over polynomials p with deg p ≤ d of max_t |F(t) − p(t)|.
It is found by the discrete Remez exchange, which is a simplex method on the dual LP.

Each iteration has a dual and a primal side:
- **Dual:** on d+2 support points S, take ψ(t) = 1/∏_{s∈S, s≠t}(t − s). This is the only measure on S (up to scale) that is orthogonal to every polynomial of degree ≤ d. Its correlation h = Σψ F / Σ|ψ| is a lower bound on eps_d.
- **Primal:** the polynomial p with p = F − h·sign ψ on S gives an upper bound.

The exchange stops when the two bounds meet. The answer therefore comes with both halves of its proof:
- the cube dual Ψ(x) = ψ(|x|)/C(n,|x|), of pure high degree d+1 and correlation eps_d (the lower bound);
- the polynomial p, which attains error eps_d everywhere (the upper bound).

With `--eps`, the output file holds certificates for both d−1 and d. The checker confirms eps_{d−1} > ε ≥ eps_d, which proves the degree is exactly d.

## Reference values (ε = 1/3, all certified)
| function | n | adeg_{1/3} | eps_{d−1} → eps_d | time |
|---|---|---|---|---|
| OR | 16 | 5 | 0.4037 → 0.2547 | <1 s |
| OR | 1024 | 37 | 0.3445 → 0.3265 | 3.5 min |
| MAJ | 64 | 44 | 0.3377 → 0.3297 | 6 s |
| THR:4 | 256 | 45 | 0.3413 → 0.3298 | 1 min |
| EXACT:3 | 128 | 36 | 0.3637 → 0.3175 | 12 s |

Cost grows with d: each exchange step is O(n·d) exact rational operations, and the rationals get long.
For d up to about 60 a run takes minutes; much beyond that it gets slow.

Related: `spalek-or-dual` (Špalek's explicit OR dual at n = 1024: its degree-32 error bound is weaker than the optimum computed here, as expected for an explicit construction).

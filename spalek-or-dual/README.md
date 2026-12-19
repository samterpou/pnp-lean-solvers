# Špalek's dual polynomial for OR at n = 1024: exact layer data (og-5bd51cecac37)

The construction follows Špalek, "A dual polynomial for OR" (arXiv:0803.4516), Definition 3:

- m = ⌊√n⌋ = 32 and S = {i² : 1 ≤ i ≤ 32} ∪ {2}.
- P(x) = 2(−1)^{n−m−1} (m!²/n!) ∏_{i ∈ {1..n}∖S} (x − i).
- The dual is Q(k) = (−1)^k P(k).

The product runs over {1..n}∖S. This is the reading that gives the paper's stated P(0) = 1 and deg P = n − m − 1.

`python spalek.py` runs in under a second and computes everything in exact rationals, in two independent ways:
- **A:** the direct product.
- **B:** divided-difference weights, C(n,t)Q(t) = c / ∏_{s∈T, s≠t}(t − s) on T = {0} ∪ S.

The two agree exactly on every layer. `results.json` has the exact rational masses, signs and tail sums.

## Results
| quantity | value |
|---|---|
| support | T = {0, 1, 2, 4, 9, …, 1024}, 34 layers |
| ‖P‖₁ = Σ C(n,t)\|P(t)\| | 11.7421154747… (Theorem 6 bound: < 27) |
| moment-matching (pure high) degree | **33**: Q is orthogonal to every polynomial of degree ≤ 32 (Σ_t C(n,t)Q(t)t^j = 0 for j = 0..32, nonzero at j = 33) |
| ⟨Q, OR⟩ (OR = +1 at 0, −1 elsewhere) | 2 exactly; normalized 0.1703270594 (so ‖P‖₁/⟨Q,OR⟩ = 5.871, Theorem 7 bound: < 14) |
| mass on layer 0 | 0.0851635297 |
| tail mass (layers ≥ 1) | 0.9148364703 (layer 1: 0.3303, layer 2: 0.3691, layer 4: 0.1506, then decaying fast down to 1.8e-22 at layer 1024) |
| signs of P | + on layers 0, 1, 2; − on every k² with k ≥ 2 |
| signs of Q = (−1)^t P | + at 0, − at 1, + at 2; then − at 4, + at 9, − at 16, … alternating (Q(k²) = (−1)^{k+1} for k ≥ 2) |

`results.json` also lists the tail sums μ(≥ t) for each support layer t.

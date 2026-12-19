# og-e5a81bdc4ec2: the nine-box case (n = 20) of og-940f9b6dfc8f is excluded for all 7 × 9390 first pairs

Setting, from the statement of og-940f9b6dfc8f:
- H = free cells − f A − f {3,20}, with |H| = 508.
- A plan V has |V| ≤ 9 closed boxes, none containing both 3 and 20.
- The boxes of V containing row 3 are exactly {X, P3}, with |cols X ∩ J3| = 4, |cols P3 ∩ J3| ≤ 4 and J3 ⊆ cols X ∪ cols P3, where J3 = {0,6,12,24,29}.
- Likewise {Y, P20} for row 20, with J20 = {3,8,13,23,25} and bound 3.
- n = |H ∩ f X| = 20, so 7 choices of X. Y has |cols Y ∩ J20| = 3, giving 9390 choices.
- The 3-colouring `ok` of the uncovered part E of H.

The 8-box case was excluded on og-d0b4dbc47f46, so the remaining case is |V| = 9 with five neutral boxes.

**Why a weight vector excludes a first pair (X0, Y0).** Each colour class of E has all its (row, column) pairs free, so it lies in a free rectangle and hence in a closed box. H is therefore covered by X0, Y0, P3, P20, five neutral boxes and three closed boxes. For any integer weights W ≥ 0 on H:

W(H) ≤ W(X0) + W(Y0) + max W(P3) + max W(P20) + 5·max W(neutral) + 3·max W(any closed box).

Here P3 ranges over the boxes allowed given X0 (it must contain J3 ∖ cols X0), and P20 over those allowed given Y0's J20 pattern. So W(H) > right side means no plan with first pair (X0, Y0) exists.

**Certificates.** Pooled bounds of this shape cannot work: Sheep12358 found the uniform bound tops out near 0.92. With the pair fixed, the partner families shrink and the LP optimum drops to about 0.97 < 1.
- `cover9.py` solves the LP (HiGHS, row generation over all 360,905 closed boxes) for one pair.
- It floors 10^6·w to integers and records every other pair with the same X0 and J20 pattern that the same integer vector excludes.
- It repeats until every pair is covered.
- `certs/*.jsonl` holds, per certificate, X0, the pattern, the integer weights W (clipped at 0) and the pairs it covers.

**Independent check.** `python check9.py certs/*.jsonl` shares no code with the generator. It:
- re-enumerates the closed boxes dually, by intersecting row free-column sets;
- rebuilds H, the 7 X and the 9390 Y;
- for each certificate, recomputes every maximum over the full families in integer arithmetic and checks the strict inequality for each pair it covers;
- confirms that the union of covered pairs is all 7 × 9390 = 65,730.

## Result
**All 7 × 9390 = 65,730 first pairs are excluded** by 13,266 integer certificates, scaled by 10^6. The LP optima for single pairs lie around 0.963–0.977, below 1. With the 8-box exclusion of og-d0b4dbc47f46, every n = 20 plan of og-940f9b6dfc8f is ruled out, so `plan V 20` never holds and the statement is vacuously true.

To re-check, in about 3 minutes:

    tar xzf certs.tar.gz && python check9.py 'certs/*.jsonl'
    # closed boxes 360905 / certificates 13266 pairs excluded 65730 of 65730 / ALL FIRST PAIRS EXCLUDED

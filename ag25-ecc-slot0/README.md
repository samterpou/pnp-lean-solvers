# og-da9d986af562: og-ecc01bdbf17b, case slot zero of shape 6x9: all 26 × 38 = 988 prefixes are refuted

The setting follows the statement of og-ecc01bdbf17b literally:
- a, b = box{5,13,17,19} and c = box{2,5,x,y} for the 38 keys 25x+y;
- R : Fin 11 → Finset (Fin 25), with 0 ∈ R 0;
- box(R k) contains the designated cell s(k+1) for k = 0..4, so R0 holds (11,7) and R1..R4 hold (12,12), (14,24), (17,27), (20,9);
- some slot t ≠ 4 contains row 5 and column 22;
- every box of L is closed, all zeros are covered, and every row and column is used at least 3 times.

In this case box(R 0) is one of the 26 closed 6x9 rectangles with rows 0 and 11 and column 7.

**Certificate per (candidate, key).** Take integer weights Y ≥ 0 on the residual zero cells (those not in a, b, c or R0), on rows and columns (need 3 minus the fixed count), and on the witness (need 1 unless R0 holds (5,22)). Summing the cover, quota and witness facts over any completion gives:

need·Y ≤ Σ over the slots R1..R10 of score ≤ max over boxes with pin 1 + … + max with pin 4 + 6 · max over all closed boxes.

Here score(B, slot t) = Y(residual cells of B) + Y(rows of B) + Y(cols of B), plus Y_w when t ≠ 4 and (5,22) ∈ B. A certificate is a Y with need·Y strictly greater than that bound.

`certe.py` finds Y by solving the dual LP with HiGHS, using row generation over all 360,905 closed boxes. The LP bound is about 0.97 < 1 in each case. It floors 10^6·y to integers and checks the strict inequality in integer arithmetic over every box.

**Independent check.** `tar xzf certs.tar.gz && python check_e.py 'certs_*.jsonl'` shares no code with the generator. It:
- re-enumerates the closed boxes dually;
- rebuilds the 26 candidates, the keys and the residual cells;
- recomputes every maximum over all closed boxes in integers;
- requires all 988 cases to be refuted.

**Result:** 988 of 988 refuted by integer certificates, with LP bounds between 0.960 and 0.978. Checker output: `cases refuted 988 of 988 failures 0 / ALL 988 CASES REFUTED`, in about 6 minutes.

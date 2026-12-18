# og-a60423b1f5b5: fractional area-680 relaxation of og-f401d070a2e3, per area-54 orbit representative

Setting, literal from og-f401d070a2e3: 14 closed slots on the fixed AG25 table (column 25 allowed, 360,905 closed
boxes, 600 zeros). Slot 0 has row 1 in, rows 0 and 3 out, and area > 48. Slot 1 has at most 8 rows. Some slot has area 54, some
slot has area in [40,44), every zero is covered, and the total area is 680.

Relaxation of og-a60423b1f5b5:
- Fix each of the 60 orbit representatives B of og-c47a2a178666 in one slot (all of them are closed 6x9 boxes).
- Make a distinct slot a unit mixture of closed boxes of the given area.
- Make the other twelve slots unit mixtures that keep their own slot rules. Slots 2..13 pool into one mixture of weight k.
- Require total area 680 and every zero covered.

Placements, given as (B slot / mixture slot); the mixture can never sit in slot 0, which needs area > 48:
- free/free, free/1, 1/free;
- 0/free and 0/1, for the 8 representatives that satisfy slot 0's rule.

That makes 196 LPs. Each one solves max t subject to coverage of every zero ≥ t:
t* ≥ 1 means feasible, and t* < 1 would come with an exact dual certificate.

**Area 40: every representative in every placement is FEASIBLE**, with exact t* in [1.10669, 1.10699]. So every zero
is covered at least 1.1 times. `all.jsonl.gz` holds, per (representative, placement), the exact t*, the exact witness
weights as (slot group, box index, weight) and the exact duals. `summary.csv` has one line per LP.

**Area 41: INFEASIBLE for every representative.** No closed box has area 41: 41 is prime, and a 1x41 or 41x1 box does
not fit in 25x30. The unit-mixture equation is therefore 0 = 1, and its rational dual is the multiplier 1 on that
equation. Closed-box counts by area: 40 → 73,500; 41 → 0; 42 → 116,300; 43 → 0; 54 → 1,000.

Exactness: HiGHS column generation over all (slot, box) columns, then the final basis solved in rationals
(python-flint). Primal feasibility is checked exactly. Dual feasibility (reduced cost ≤ 0) is checked exactly on every
eligible (slot, box) column. Primal value = dual value.

Independent check: `python verify680.py all.jsonl.gz` rebuilds the boxes and checks every witness exactly:
- closedness and the slot rules of every weighted box;
- unit mixture sums, with the pooled free slots summing to their count;
- total area 54 + Σ w·area = 680;
- coverage ≥ 1 on all 600 zeros.

All 196 pass. To recompute everything: `python lp680.py 0 60 out.jsonl` (about 2 min per LP; split the range over workers).

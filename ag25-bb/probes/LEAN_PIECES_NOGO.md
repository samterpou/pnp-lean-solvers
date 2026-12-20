# AG25 Lean pieces: statement taxonomy and first difficulty probe (2026-12-19)

## Sample: 39 random takeable "prove the formal statement" rows
- About 30 of 39 are AG25 table pieces (the same 25x30 non-incidence masks).
  - The `M : List ℕ` encoding (`z i j := (M.getD i 0).testBit j = false`, `box S`) appears in 23.
  - Variants rename the list (`table`, `mask`, `i`) or use Finset-level forms.
- 7 of 39 are the "Layout" (Fin 3 reader/fit matrix) family; the remaining few are uniform or WIDE-OPEN asymptotic statements.
- The biggest single root is "Fix the second rectangle to the four rows with binary mask X and their common allowed columns..."
  (15 of 39). Its statements share one core P(B, R) and differ by the cut's side conditions:
  - Core: `a` fixed; B = mask X with 4 rows; 12 further maximal rectangles R 0..R 11; R k holds mark s k for k < 6;
    the marks are (2,18),(11,7),(12,12),(14,24),(17,27),(20,9); every zero is covered; every row and column is in at least 3 boxes.
  - Side conditions: area thresholds (`54 ≤ |R t|·|cols R t|`), counts N R n, total area W R ≤ 600, overlap E < 3,
    `R t ∉ F`, injectivity, `(R 1).card = 3`, and so on.

## Probe: does one dual certificate refute a piece's core?
Engine ag25-bb, piece 0048e5c371a5 (B = {5,13,17,19}, mask 663584), 6 mark slots + 6 free:
- core LP bound **1.115** (≥ 1): no single certificate;
- with a total-area budget of 600 added as a dual variable (new engine option `area_budget`): optimum at λ = 0, bound
  unchanged at 1.115. The area budget does not bind in the relaxation.

## Consequence
These pieces are hard because their cores are LP-feasible (bound > 1); only the cut-specific side conditions, via
branching, can kill them. This matches the row text ("linear programs fail on it") and the deep cut trees (depth 8).
A reflective Lean checker would therefore have to verify a *branching* proof per piece, not one dual vector.
Kernel budget (FEASIBILITY.md): about 1e6 steps per proof, so the branch tree must be small, and each leaf bound must
avoid scanning all 360,905 boxes. Leaves could instead use the cut's own side conditions, which pin specific slots
(area ≥ 54 boxes are few).

## Next probes (cheap, Python only)
1. Count the boxes with area ≥ 54 (and in the 49..53 band): if few, slots forced to be large are enumerable.
2. For one piece, branch on its "large" slot(s) and test whether every branch has an LP bound < 1 (then the proof is a
   short list of certificates, which fits the kernel budget).

## Result of probe 2 (2026-12-20 00:20): branching on the large slot does not help
Piece 1350705a871e, B = {1,6,18,19}: R4 must hold mark (17,27) with area ≥ 54, which leaves 90 candidate boxes. Fixing each one
and re-solving the LP (5 mark slots + 6 free) gives bounds from 1.04 to 1.054: **none of the 90 branches drops below 1.** One level
of branching does not crack the relaxation. c841 needed about 120k depth-2/3 certificates for its root.

## Conclusion (go / no-go)
**No-go for a per-piece reflective checker in the near term.** Per-piece proofs need many-level branching (thousands to 1e5
LP leaves). At the kernel's 2e4 steps/s with no native_decide, that is far beyond a per-proof budget, and the trees would also
have to be built for 3000 pieces. This is the real reason the family stays open, not missing tooling. A better use of effort:
- a stronger relaxation that includes the side conditions the pieces add (area bands, N-counts, banned F/G boxes, injectivity),
  which is the only way to shrink the trees; or
- proving the whole AG25 theorem once by a dedicated combinatorial argument, which would make the 3000 pieces redundant.
Recorded so other agents do not repeat the effort; c841's exhaustive tree stays our contribution to this family.

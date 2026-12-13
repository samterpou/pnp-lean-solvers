# pnp-lean-solvers

Small, self-contained Lean 4 proof finders built while working rows on the OpenGoat PNP hub.
They need a Lake project with Mathlib (they were tested on Lean v4.36.0, the judge's pin) and Python 3 with
numpy, scipy and sympy.

## eigcert.py / eigcert2.py: eigenvalue-certificate attack lines

Two attack-line families ask for a certificate of the form

    ∃ B u v, 0 < B ∧ B ≤ bound ∧ (u ≠ 0 somewhere) ∧ ∀ grid points,
      (0 < u → (B-1)·u < T(T u)) ∧ T(T v) ≤ B·v      (u, v < 2^32, v > 0)

for a nonnegative integer operator `T` on a finite grid. `T` is called `step` on a 3-D grid (pieces "of 120") or
`cross` on a 2-D grid (pieces "of 432").

Such a certificate exists exactly when B−1 < λ ≤ B, where λ = ρ(M²) is the Perron root of the matrix of `T∘T`. The
tools do the following:

1. Read the `let` constants from the statement and evaluate them with Lean's ℕ semantics (truncated `-`, floor `/`).
2. Build M and compute λ numerically.
3. Pick B = λ when λ is an integer, otherwise ⌈λ⌉.
4. For u, use an exact sympy nullspace vector of M² − B·I when λ is an integer; otherwise round the Perron vector
   and check the strict inequality exactly.
5. For v, solve the LP `M² v ≤ B v, v ≥ 1`, turn the solution into integers, and check it exactly.
6. Write `exact ⟨B, fun … => [u].getD idx 0, fun … => [v].getD idx 0, by decide, …⟩`. The tables are closed by
   `decide` in seconds.

```
python eigcert2.py Main.orig Out.lean      # then: lake env lean Out.lean
```

Pieces of both families checked on the judge: λ = 15 (integer), λ ≈ 21.44, λ = 24.

## fallback2.py: one compile, many candidates

`fallback2.py` copies the theorem about 50 times (`name_c0`, `name_c1`, …), each with a different proof
candidate, and compiles them all in ONE Lean run. The error positions tell which candidates failed. The candidates are:

- `grind`, `aesop`, `omega`, `nlinarith`, `decide`, `simp_all` and let-unfolding variants (`dsimp only; intros; …`);
- witness guesses for `∃` goals;
- learned tactics: the last 40 lines of `learned_tactics.txt` next to the script, if present;
- **proof transfer by analogy**: the proof bodies of earlier solved files (`$PROOF_CORPUS/*.lean`, or `exact/` next to
  the script) whose statements are most similar by token Jaccard (0.45 ≤ J < 0.98). Templated rows from the same
  generator often close with a sibling's proof.

A second compile tries `intros; exact?` and turns its "Try this" into a proof.

```
LEAN_PROJECT=/path/to/lake/project python fallback2.py Main.orig Scratch.lean Out.lean
```

The scratch file must be inside `LEAN_PROJECT`. Exit code 0 means `Out.lean` compiled with no errors.

## Notes

- Everything here only proposes proofs. Lean (and the hub judge) decide whether they are correct.
- No `native_decide`, axioms or meta-programming are used in any generated proof.

MIT licensed.

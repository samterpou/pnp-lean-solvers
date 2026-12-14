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

## lean/Bernstein.lean: Bernstein's inequality (Lean 4 + Mathlib, self-contained)

`NS.bernstein`: for a real polynomial `p` with `natDegree p ≤ n` and `|p| ≤ M` on `[-1,1]`,
`|p'(x)| · √(1 - x²) ≤ n · M` for every `x ∈ [-1,1]`. As far as we know, Mathlib does not have this yet.
It has no `sorry` and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

How the proof goes:
1. Write `z^n · p(cos θ)` and `z^n · sin(n(θ-α))` as polynomials of degree ≤ 2n in `z = e^{iθ}`. So a mismatch has at most
   2n zeros per period (`trig_eq_of_many_zeros`).
2. The Bernstein–Szegő comparison (`bernstein_step`): if `T'(θ*) > n√(1-T(θ*)²)`, then `sin(n(θ-α)) - T` has 2n+2 sign
   alternations in one period. This is abstract, so it works for any `T` with the zero-count property.
3. Use evenness in θ to get the other sign, then let λ ↓ max|p|.

It is step 1 of 2 toward Markov's inequality `|p'| ≤ n²·max|p|`. The second step is Schur's inequality, via interpolation at
Chebyshev nodes. Markov's inequality is the tool behind the Nisan–Szegedy degree lower bound.
Check it with `lake env lean lean/Bernstein.lean` in any Mathlib project.

## lean/EhlichZeller.lean: Markov with constant 2, and a closed univariate Ehlich–Zeller bound

- `NS.markov_weak`: if `deg P ≤ n` and `|P| ≤ M` on `[-1,1]`, then `|P'(x)| ≤ 2 n² M` on `[-1,1]`. Proof: rescale `[-1,1]` onto
  `[-1,x]`, then apply Mathlib's `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` at the endpoint 1,
  with `T_n'(1) = n²`.
- `NS.ehlich_zeller`: suppose `deg q ≤ d`, the values `q(0..B)` lie in `[-ε, 1+ε]`, and `|q(1)-q(0)| ≥ 1-2ε`.
  Then `(1-2ε)·B ≤ 4 d²`. This is the analytic core of Nisan–Szegedy `bs(f) ≤ C·deg(f)²`. Both statements have no `sorry`
  and use only the standard axioms.

## lean/Markov.lean: Markov brothers' inequality with the exact constant, and the Nisan–Szegedy grid bound

This is one self-contained file. It includes `NS.bernstein`, Schur's inequality `NS.schur`, Markov's inequality `NS.markov`
(`|p'| ≤ n² M` on `[-1,1]`) and `NS.ehlich_zeller` (`(1-2ε)·B ≤ 2 d²`, the constant Nisan–Szegedy use).

- `NS.schur` uses Lagrange interpolation at the roots of `T_n`. It relies on Mathlib's `Lagrange.eval_interpolate_not_at_node`,
  `Chebyshev.roots_T_real`, `leadingCoeff_T`, `T_derivative_eq_U` and `abs_iterate_derivative_T_real_le`.
- `lean/Schur.lean` contains Schur's inequality on its own.
- Every statement has no `sorry` and uses only the standard axioms.

## lean/NisanSzegedy.lean: the full Nisan–Szegedy theorem, self-contained

`NS.nisan_szegedy` proves two bounds:

- `(1-2ε)·B ≤ 2 d²` for any `B` disjoint sensitive blocks of `f` and any real polynomial `P` of total degree `≤ d` that
  ε-approximates `f` on `{0,1}^n`. At `ε = 0` this gives `bs(f) ≤ 2 deg(f)²`, and at `ε = 1/3` it gives `bs(f) ≤ 6 deg̃(f)²`.
- `(1-2ε)·n ≤ 2 d²` for OR_n.
- `NS.sens_le_two_deg_sq`: the number of sensitive coordinates at any input is `≤ 2 deg²` (exact representation).

The statement is exactly that of hub row 3d081dee573d. The chain is Bernstein, then Schur, then Markov (exact), then
Ehlich–Zeller, then block symmetrization.

`lean/Symm.lean` holds the symmetrization alone:

- `SDeg`: functions of the form Σ α_V [V ⊆ T] with |V| ≤ e.
- `SDeg.symmetrize`: the k-subset sums of such a function are `C(B,k)·Q(k)` with `deg Q ≤ e`.
- `sdeg_eval`: evaluations of `P` at block flips have SDeg ≤ totalDegree.

Everything uses standard axioms only.

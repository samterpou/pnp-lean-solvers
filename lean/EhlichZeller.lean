import Mathlib

/-!
# Univariate Ehlich–Zeller bound, closed: (1 - 2ε)·B ≤ 4 d²

Markov's inequality with constant 2 (from Mathlib's endpoint extremality of Chebyshev polynomials), plus the discrete
grid argument (continuous maximum, nearest grid point, Lipschitz bound by the mean value theorem). This is the analytic core
of Nisan–Szegedy's bs(f) ≤ C·deg(f)²; here C = 4 before symmetrization. Self-contained; Claude, Dec 13 2026.
-/


/-!
# Nisan–Szegedy, discrete step

From a univariate polynomial `q` of degree ≤ d that is ε-bounded on the grid {0,…,B} and jumps by ≥ 1−2ε between 0 and 1,
plus Markov's inequality on `[0,B]` (taken here as a hypothesis), derive `(1−2ε)·B ≤ 2d²`.
-/

namespace NS


open Polynomial Set

/-- Core: `|P| ≤ 1` on `[-1,1]`, `deg P ≤ n`, `x ∈ [0,1]` ⇒ `|P'(x)| ≤ 2 n²`. -/
lemma markov_half (P : ℝ[X]) (n : ℕ) (hdeg : P.natDegree ≤ n) (hb : ∀ y ∈ Icc (-1 : ℝ) 1, |P.eval y| ≤ 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |P.derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 := by
  set a : ℝ := (x + 1) / 2 with ha
  have ha1 : 1 / 2 ≤ a := by rw [ha]; linarith
  have ha2 : a ≤ 1 := by rw [ha]; linarith
  set q : ℝ[X] := C a * X + C (a - 1) with hq
  set R : ℝ[X] := P.comp q with hR
  have hqeval : ∀ y, q.eval y = a * y + (a - 1) := by intro y; simp [hq]
  have hRdeg : R.degree ≤ (n : ℕ) := by
    apply degree_le_of_natDegree_le
    calc R.natDegree ≤ P.natDegree * q.natDegree := natDegree_comp_le
      _ ≤ n * 1 := by
          gcongr
          rw [hq]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C (a - 1)).le.trans zero_le_one))
      _ = n := mul_one n
  have hRb : ∀ y ∈ Icc (-1 : ℝ) 1, |R.eval y| ≤ 1 := by
    intro y hy
    rw [hR, eval_comp, hqeval]
    apply hb
    constructor <;> nlinarith [hy.1, hy.2]
  have hRneg : ∀ y ∈ Icc (-1 : ℝ) 1, |(-R).eval y| ≤ 1 := by
    intro y hy; rw [eval_neg, abs_neg]; exact hRb y hy
  have hRnegdeg : (-R).degree ≤ (n : ℕ) := by rw [degree_neg]; exact hRdeg
  have hT1 : (derivative (Chebyshev.T ℝ (n : ℤ))).eval 1 = (n : ℝ) ^ 2 := by
    rw [Chebyshev.derivative_T_eval_one]; push_cast; ring
  have e1 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1) le_rfl hRdeg hRb
  have e2 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1) le_rfl hRnegdeg hRneg
  simp only [Function.iterate_one] at e1 e2
  rw [hT1] at e1 e2
  have hRd : R.derivative.eval 1 = a * P.derivative.eval x := by
    rw [hR, derivative_comp, eval_mul, eval_comp, hqeval]
    have : q.derivative = C a := by rw [hq]; simp
    rw [this, eval_C]
    congr 2; rw [ha]; ring
  rw [derivative_neg, eval_neg, hRd] at e2
  rw [hRd] at e1
  rw [abs_le]
  constructor <;> nlinarith

/-- **Markov's inequality with constant 2.** -/
theorem markov_weak (P : ℝ[X]) (n : ℕ) (hdeg : P.natDegree ≤ n) (M : ℝ)
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |P.eval y| ≤ M) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |P.derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 ⟨by norm_num, le_rfl⟩)
  -- normalize by M + ε
  have key : ∀ ε > 0, |P.derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 * (M + ε) := by
    intro ε hε
    have hL : 0 < M + ε := by linarith
    set Q : ℝ[X] := C (M + ε)⁻¹ * P with hQ
    have hQdeg : Q.natDegree ≤ n := (natDegree_C_mul_le _ _).trans hdeg
    have hQb : ∀ y ∈ Icc (-1 : ℝ) 1, |Q.eval y| ≤ 1 := by
      intro y hy
      rw [hQ, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, mul_one]
      linarith [hM y hy]
    have hQd : Q.derivative.eval x = (M + ε)⁻¹ * P.derivative.eval x := by
      rw [hQ, derivative_C_mul, eval_mul, eval_C]
    have bound : |Q.derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 := by
      rcases le_total 0 x with h0 | h0
      · exact markov_half Q n hQdeg hQb x h0 hx.2
      · -- reflect: S(y) = Q(-y)
        set S : ℝ[X] := Q.comp (-X) with hS
        have hSdeg : S.natDegree ≤ n := by
          calc S.natDegree ≤ Q.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
            _ ≤ n * 1 := by gcongr; simp
            _ = n := mul_one n
        have hSb : ∀ y ∈ Icc (-1 : ℝ) 1, |S.eval y| ≤ 1 := by
          intro y hy; rw [hS, eval_comp]; simp only [eval_neg, eval_X]
          exact hQb (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have := markov_half S n hSdeg hSb (-x) (by linarith) (by linarith [hx.1])
        rw [hS, derivative_comp] at this
        simp only [derivative_neg, derivative_X, eval_mul, eval_neg, eval_one, eval_comp, eval_X, neg_neg] at this
        rwa [abs_mul, abs_neg, abs_one, one_mul] at this
    rw [hQd, abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL] at bound
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hn2 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by positivity
  rcases eq_or_lt_of_le hn2 with h0 | hpos
  · have := key 1 one_pos; rw [← h0] at this ⊢; linarith
  · have := key (ε / (2 * (n : ℝ) ^ 2)) (div_pos hε hpos)
    rw [mul_add, mul_div_cancel₀ _ hpos.ne'] at this
    exact this



open Set

/-- A polynomial's derivative bound gives a Lipschitz bound between two points of a convex set. -/
lemma poly_lip (q : Polynomial ℝ) {s : Set ℝ} (hs : Convex ℝ s) {L : ℝ}
    (hL : ∀ x ∈ s, |q.derivative.eval x| ≤ L) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |q.eval y - q.eval x| ≤ L * |y - x| := by
  have hd : ∀ z ∈ s, HasDerivWithinAt (fun t => q.eval t) (q.derivative.eval z) s z :=
    fun z _ => (q.hasDerivAt z).hasDerivWithinAt
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun z hz => by simpa [Real.norm_eq_abs] using hL z hz) hx hy
  simpa [Real.norm_eq_abs] using this

theorem discreteR (q : Polynomial ℝ) (D : ℝ) (hD : 0 ≤ D) (B : ℕ) (ε : ℝ) (hB : 0 < B) (hε : 0 ≤ ε)
    (hgrid : ∀ k : ℕ, k ≤ B → -ε ≤ q.eval (k : ℝ) ∧ q.eval (k : ℝ) ≤ 1 + ε)
    (hjump : 1 - 2 * ε ≤ |q.eval 1 - q.eval 0|)
    (markov : ∀ M : ℝ, (∀ x ∈ Icc (0 : ℝ) B, |q.eval x - 1 / 2| ≤ M) →
      ∀ x ∈ Icc (0 : ℝ) B, |q.derivative.eval x| ≤ 2 * D / B * M) :
    (1 - 2 * ε) * (B : ℝ) ≤ 2 * D := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  by_cases hbig : (B : ℝ) ≤ 2 * D
  · nlinarith
  push Not at hbig
  set r := D / B with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 / 2 := by rw [hr, div_lt_iff₀ hBpos]; linarith
  -- the continuous maximum M of |q − 1/2| on [0,B]
  obtain ⟨xs, hxs, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_isMaxOn
    ⟨0, ⟨le_rfl, hBpos.le⟩⟩ ((q.continuous.sub continuous_const).abs.continuousOn)
  set M := |q.eval xs - 1 / 2| with hM
  have hMb : ∀ x ∈ Icc (0 : ℝ) B, |q.eval x - 1 / 2| ≤ M := fun x hx => hmax hx
  have hM0 : 0 ≤ M := abs_nonneg _
  have hderiv := markov M hMb
  have hL : ∀ x ∈ Icc (0 : ℝ) B, |q.derivative.eval x| ≤ 2 * r * M := by
    intro x hx; have := hderiv x hx; rw [hr]; calc _ ≤ _ := this
      _ = _ := by ring
  -- jump: 1 − 2ε ≤ 2rM
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) B := ⟨zero_le_one, by exact_mod_cast hB⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) B := ⟨le_rfl, hBpos.le⟩
  have hj := poly_lip q (convex_Icc 0 (B : ℝ)) hL h0 h1
  simp only [sub_zero, abs_one, mul_one] at hj
  have hA : 1 - 2 * ε ≤ 2 * r * M := hjump.trans hj
  -- nearest grid point k to xs
  set k := ⌊xs + 1 / 2⌋₊ with hk
  have hxs0 : 0 ≤ xs := hxs.1
  have hkle : (k : ℝ) ≤ xs + 1 / 2 := Nat.floor_le (by linarith)
  have hklt : xs + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  have hkB : k ≤ B := by
    have : (k : ℝ) < B + 1 := by linarith [hxs.2]
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hkI : (k : ℝ) ∈ Icc (0 : ℝ) B := ⟨Nat.cast_nonneg _, by exact_mod_cast hkB⟩
  have hdist : |xs - k| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hlip := poly_lip q (convex_Icc 0 (B : ℝ)) hL hkI hxs
  have hgk := hgrid k hkB
  have hgk' : |q.eval (k : ℝ) - 1 / 2| ≤ 1 / 2 + ε := by rw [abs_le]; constructor <;> linarith [hgk.1, hgk.2]
  have hMle : M ≤ 1 / 2 + ε + r * M := by
    have e1 : M ≤ |q.eval (k : ℝ) - 1 / 2| + |q.eval xs - q.eval (k : ℝ)| := by
      rw [hM]; calc |q.eval xs - 1 / 2| = |(q.eval (k : ℝ) - 1 / 2) + (q.eval xs - q.eval (k : ℝ))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e2 : 2 * r * M * |xs - k| ≤ 2 * r * M * (1 / 2) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    linarith
  -- combine: (1−2ε)(1−r) ≤ 2rM(1−r) ≤ 2r(1/2+ε) ⇒ 1−2ε ≤ 2r
  have hM' : M * (1 - r) ≤ 1 / 2 + ε := by linarith
  have key : (1 - 2 * ε) * (1 - r) ≤ r * (1 + 2 * ε) := by
    have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ 1 - r)
    have h2 : 2 * r * M * (1 - r) ≤ 2 * r * (1 / 2 + ε) := by
      have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 2 * r)
      linarith
    linarith
  have hfin : 1 - 2 * ε ≤ 2 * r := by nlinarith
  calc (1 - 2 * ε) * (B : ℝ) ≤ 2 * r * B := mul_le_mul_of_nonneg_right hfin hBpos.le
    _ = 2 * D := by rw [hr]; field_simp


/-- **Univariate Ehlich–Zeller bound, closed (no Markov hypothesis).** A real polynomial of degree ≤ d whose values at
0, 1, …, B lie in [-ε, 1+ε], with |q(1) - q(0)| ≥ 1 - 2ε, satisfies (1 - 2ε)·B ≤ 4 d². -/
theorem ehlich_zeller (q : Polynomial ℝ) (d B : ℕ) (hq : q.natDegree ≤ d) (ε : ℝ) (hB : 0 < B) (hε : 0 ≤ ε)
    (hgrid : ∀ k : ℕ, k ≤ B → -ε ≤ q.eval (k : ℝ) ∧ q.eval (k : ℝ) ≤ 1 + ε)
    (hjump : 1 - 2 * ε ≤ |q.eval 1 - q.eval 0|) :
    (1 - 2 * ε) * (B : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have h := discreteR q (2 * (d : ℝ) ^ 2) (by positivity) B ε hB hε hgrid hjump ?_
  · linarith
  intro M hM x hx
  -- P(y) = q(B (y+1)/2) - 1/2 on [-1,1]
  set lin : Polynomial ℝ := Polynomial.C ((B : ℝ) / 2) * Polynomial.X + Polynomial.C ((B : ℝ) / 2) with hlin
  have hlineval : ∀ y, lin.eval y = (B : ℝ) / 2 * y + (B : ℝ) / 2 := by intro y; simp [hlin]
  set P : Polynomial ℝ := q.comp lin - Polynomial.C (1 / 2) with hP
  have hPdeg : P.natDegree ≤ d := by
    rw [hP]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    calc (q.comp lin).natDegree ≤ q.natDegree * lin.natDegree := Polynomial.natDegree_comp_le
      _ ≤ d * 1 := by
          gcongr
          rw [hlin]
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) ((Polynomial.natDegree_C _).le.trans zero_le_one))
      _ = d := mul_one d
  have hPb : ∀ y ∈ Icc (-1 : ℝ) 1, |P.eval y| ≤ M := by
    intro y hy
    rw [hP, Polynomial.eval_sub, Polynomial.eval_comp, hlineval, Polynomial.eval_C]
    apply hM
    constructor <;> nlinarith [hy.1, hy.2]
  set y : ℝ := 2 * x / B - 1 with hy
  have hyI : y ∈ Icc (-1 : ℝ) 1 := by
    rw [hy]; constructor
    · have : 0 ≤ 2 * x / B := by have := hx.1; positivity
      linarith
    · have : 2 * x / B ≤ 2 := by rw [div_le_iff₀ hBpos]; linarith [hx.2]
      linarith
  have hmk := markov_weak P d hPdeg M hPb y hyI
  have hPd : P.derivative.eval y = (B : ℝ) / 2 * q.derivative.eval x := by
    rw [hP, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_comp,
      Polynomial.eval_mul, Polynomial.eval_comp, hlineval]
    have : lin.derivative = Polynomial.C ((B : ℝ) / 2) := by rw [hlin]; simp
    rw [this, Polynomial.eval_C]
    congr 2; rw [hy]; field_simp; ring
  rw [hPd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) / 2)] at hmk
  rw [show 2 * (2 * (d : ℝ) ^ 2) / B * M = (2 * (d : ℝ) ^ 2 * M) / ((B : ℝ) / 2) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

end NS

#print axioms NS.ehlich_zeller

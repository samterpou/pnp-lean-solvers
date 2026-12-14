import Mathlib

/-!
# Bernstein's inequality for real polynomials on [-1,1] (Nisan–Szegedy research, step S2b)

`|p'(x)| · √(1 - x²) ≤ n · max_{[-1,1]} |p|` for `deg p ≤ n`.
Route: write `p(cos θ)/λ - sin(n(θ-α))` as `e^{-inθ}` times a polynomial of degree ≤ 2n (so at most 2n zeros per period);
if `T = p(cos θ)/λ` had `T'(θ*) > n√(1-T(θ*)²)`, choose `α` with `sin(n(θ*-α)) = T(θ*)`. Then
`sin(n(θ-α)) - T` has 2n+2 sign alternations in one period, a contradiction. Self-contained; Claude, Dec 13 2026.
-/

namespace NS

open Complex Polynomial Finset

noncomputable def cosPoly (p : ℝ[X]) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C ((p.coeff k : ℂ) / 2 ^ k) * X ^ (n - k) * (X ^ 2 + 1) ^ k

lemma natDegree_cosPoly_le (p : ℝ[X]) (n : ℕ) : (cosPoly p n).natDegree ≤ 2 * n := by
  unfold cosPoly
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  calc (C ((p.coeff k : ℂ) / 2 ^ k) * X ^ (n - k) * (X ^ 2 + 1) ^ k).natDegree
      ≤ (C ((p.coeff k : ℂ) / 2 ^ k) * X ^ (n - k)).natDegree + ((X ^ 2 + 1 : ℂ[X]) ^ k).natDegree :=
        natDegree_mul_le
    _ ≤ (n - k) + 2 * k := by
        gcongr
        · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
        · exact (natDegree_pow_le).trans (by
            have : (X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 := by
              have := natDegree_add_le (X ^ 2 : ℂ[X]) 1
              simp
            nlinarith)
    _ ≤ 2 * n := by omega

theorem eval_cosPoly (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (θ : ℝ) :
    (cosPoly p n).eval (exp (θ * I)) = exp (θ * I) ^ n * ((p.eval (Real.cos θ) : ℝ) : ℂ) := by
  set z := exp (θ * I) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hpe : p.eval (Real.cos θ) = ∑ k ∈ range (n + 1), p.coeff k * Real.cos θ ^ k :=
    eval_eq_sum_range' (by omega) _
  rw [hpe]; push_cast
  rw [show Complex.cos (θ : ℂ) = (z + z⁻¹) / 2 by
    rw [hz, Complex.cos, ← Complex.exp_neg, neg_mul], mul_sum]
  unfold cosPoly
  rw [Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  have hn : z ^ n = z ^ (n - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
  have hzz : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp
  rw [hn, div_pow, hzz, mul_pow]
  generalize z + z⁻¹ = w
  ring

noncomputable def sinPoly (n : ℕ) (α : ℝ) : ℂ[X] :=
  C (exp (-(n * α : ℝ) * I) / (2 * I)) * X ^ (2 * n) - C (exp ((n * α : ℝ) * I) / (2 * I))

lemma natDegree_sinPoly_le (n : ℕ) (α : ℝ) : (sinPoly n α).natDegree ≤ 2 * n := by
  unfold sinPoly
  refine (natDegree_sub_le _ _).trans ?_
  simp only [natDegree_C, max_le_iff, zero_le, and_true]
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem eval_sinPoly (n : ℕ) (α θ : ℝ) :
    (sinPoly n α).eval (exp (θ * I)) = exp (θ * I) ^ n * ((Real.sin (n * (θ - α)) : ℝ) : ℂ) := by
  set w := exp (θ * I) with hw
  have hw0 : w ^ n ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h1 : exp (((n * (θ - α) : ℝ) : ℂ) * I) = w ^ n * exp (-((n * α : ℝ) : ℂ) * I) := by
    rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : exp (-((n * (θ - α) : ℝ) : ℂ) * I) = exp (((n * α : ℝ) : ℂ) * I) / w ^ n := by
    rw [eq_div_iff hw0, hw, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  unfold sinPoly
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [Complex.ofReal_sin, Complex.sin, h1, h2]
  have hI : (2 * I) ≠ 0 := by simp [Complex.I_ne_zero]
  rw [show w ^ (2 * n) = w ^ n * w ^ n by ring]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma exp_I_injOn (θ₀ : ℝ) :
    Set.InjOn (fun θ : ℝ => Complex.exp (θ * I)) (Set.Ico θ₀ (θ₀ + 2 * Real.pi)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  have hk' : (x : ℝ) = y + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hx.1, hx.2, hy.1, hy.2]
    have h1' : (k : ℝ) < 1 := by nlinarith
    have h2' : (-1 : ℝ) < k := by nlinarith
    have : k < 1 := by exact_mod_cast h1'
    have : -1 < k := by exact_mod_cast h2'
    omega
  rw [hk', hk0]; simp

/-- **S2b part 1.** If `p(cos θ)/λ = sin(n(θ-α))` at more than `2n` distinct points of one period,
then it holds at every `θ`. -/
theorem trig_eq_of_many_zeros (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (lam α θ₀ : ℝ)
    (S : Finset ℝ) (hS : ∀ θ ∈ S, θ ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi)) (hcard : 2 * n < S.card)
    (hz : ∀ θ ∈ S, p.eval (Real.cos θ) / lam = Real.sin (n * (θ - α))) :
    ∀ θ : ℝ, p.eval (Real.cos θ) / lam = Real.sin (n * (θ - α)) := by
  classical
  set Q : ℂ[X] := C ((lam : ℂ)⁻¹) * cosPoly p n - sinPoly n α with hQ
  have hev : ∀ θ : ℝ, Q.eval (exp (θ * I)) =
      exp (θ * I) ^ n * (((p.eval (Real.cos θ) / lam - Real.sin (n * (θ - α)) : ℝ)) : ℂ) := by
    intro θ
    rw [hQ, eval_sub, eval_mul, eval_C, eval_cosPoly p n hp, eval_sinPoly]
    push_cast; ring
  have hdeg : Q.natDegree ≤ 2 * n :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_cosPoly_le p n))
      (natDegree_sinPoly_le n α))
  have hQ0 : Q = 0 := by
    by_contra hne
    have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (θ * I)) S :=
      (exp_I_injOn θ₀).mono (fun θ h => hS θ h)
    have himg : S.image (fun θ : ℝ => Complex.exp (θ * I)) ⊆ Q.roots.toFinset := by
      intro z hz'
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hz'
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hev, hz θ hθ, sub_self]
      simp
    have : S.card ≤ Q.natDegree :=
      calc S.card = (S.image (fun θ : ℝ => Complex.exp (θ * I))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card himg
        _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := card_roots' Q
    omega
  intro θ
  have h := hev θ
  rw [hQ0, eval_zero] at h
  have hne : exp (θ * I) ^ n ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h' := (mul_eq_zero.mp h.symm).resolve_left hne
  have := Complex.ofReal_eq_zero.mp h'
  linarith


open Real

theorem zeros_of_alternating (g : ℝ → ℝ) (hg : Continuous g) (a : ℕ → ℝ) (m : ℕ)
    (ha : ∀ j < m, a j < a (j + 1))
    (hs : ∀ j < m, g (a j) * g (a (j + 1)) < 0) :
    ∃ z : ℕ → ℝ, (∀ j < m, a j < z j ∧ z j < a (j + 1) ∧ g (z j) = 0) := by
  classical
  have key : ∀ j < m, ∃ x, a j < x ∧ x < a (j + 1) ∧ g x = 0 := by
    intro j hj
    have hab := ha j hj
    have hcont : ContinuousOn g (Set.Icc (a j) (a (j + 1))) := hg.continuousOn
    rcases lt_or_gt_of_ne (show g (a j) ≠ 0 from fun h => by have := hs j hj; rw [h, zero_mul] at this; exact lt_irrefl _ this)
      with hneg | hpos
    · have hpos' : 0 < g (a (j + 1)) := by
        by_contra hle; push Not at hle; nlinarith [hs j hj]
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab.le hcont ⟨hneg, hpos'⟩
      exact ⟨x, hx.1, hx.2, hx0⟩
    · have hneg' : g (a (j + 1)) < 0 := by
        by_contra hle; push Not at hle; nlinarith [hs j hj]
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hab.le hcont ⟨hneg', hpos⟩
      exact ⟨x, hx.1, hx.2, hx0⟩
  refine ⟨fun j => if h : j < m then (key j h).choose else 0, ?_⟩
  intro j hj
  simp only [hj, dite_true]
  exact (key j hj).choose_spec

/-- The zeros are distinct: a Finset of `m` zeros in `(a 0, a m)`. -/
theorem card_zeros_of_alternating (g : ℝ → ℝ) (hg : Continuous g) (a : ℕ → ℝ) (m : ℕ)
    (ha : ∀ j < m, a j < a (j + 1))
    (hs : ∀ j < m, g (a j) * g (a (j + 1)) < 0) :
    ∃ S : Finset ℝ, S.card = m ∧ ∀ x ∈ S, a 0 < x ∧ x < a m ∧ g x = 0 := by
  classical
  obtain ⟨z, hz⟩ := zeros_of_alternating g hg a m ha hs
  have amono : ∀ i j, i ≤ j → j ≤ m → a i ≤ a j := by
    intro i j hij hjm
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih => exact (ih (by omega)).trans (ha k (by omega)).le
  have zmono : ∀ i j, i < j → j < m → z i < z j := by
    intro i j hij hjm
    calc z i < a (i + 1) := (hz i (by omega)).2.1
      _ ≤ a j := amono (i + 1) j hij hjm.le
      _ < z j := (hz j hjm).1
  have hinj : Set.InjOn z (Finset.range m) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (zmono i j h hj).ne
    · exact absurd hij (zmono j i h hi).ne'
  refine ⟨(Finset.range m).image z, by rw [Finset.card_image_of_injOn hinj, Finset.card_range], ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hj' := Finset.mem_range.mp hj
  refine ⟨?_, ?_, (hz j hj').2.2⟩
  · exact (amono 0 j (Nat.zero_le _) hj'.le).trans_lt (hz j hj').1
  · exact (hz j hj').2.1.trans_le (amono (j + 1) m hj' le_rfl)


/-- A zero with negative derivative: positive just left, negative just right, inside any interval around it. -/
lemma sign_near (g : ℝ → ℝ) (x d L R : ℝ) (hd : HasDerivAt g d x) (hd0 : d < 0) (hgx : g x = 0)
    (hL : L < x) (hR : x < R) :
    ∃ y1 y2, L < y1 ∧ y1 < x ∧ x < y2 ∧ y2 < R ∧ 0 < g y1 ∧ g y2 < 0 := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ, slope g x y < 0 := ht.eventually (gt_mem_nhds hd0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set r := min (ε / 2) (min ((x - L) / 2) ((R - x) / 2)) with hr
  have hr0 : 0 < r := by simp only [hr, lt_min_iff]; refine ⟨by linarith, by linarith, by linarith⟩
  have hrε : r < ε := by have := min_le_left (ε / 2) (min ((x - L) / 2) ((R - x) / 2)); linarith
  have hrL : r < x - L := by
    have := (min_le_right (ε / 2) _).trans (min_le_left ((x - L) / 2) ((R - x) / 2)); linarith
  have hrR : r < R - x := by
    have := (min_le_right (ε / 2) _).trans (min_le_right ((x - L) / 2) ((R - x) / 2)); linarith
  have s1 := hball (y := x - r) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
    (by simp; linarith)
  have s2 := hball (y := x + r) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    (by simp; linarith)
  rw [slope_def_field, hgx, sub_zero] at s1 s2
  refine ⟨x - r, x + r, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have hneg : x - r - x < 0 := by linarith
    by_contra h; push Not at h
    have : 0 ≤ g (x - r) / (x - r - x) := div_nonneg_of_nonpos h hneg.le
    linarith
  · have hpos : 0 < x + r - x := by linarith
    by_contra h; push Not at h
    have : 0 ≤ g (x + r) / (x + r - x) := div_nonneg h hpos.le
    linarith

/-- **Bernstein–Szegő step.** -/
theorem bernstein_step (T : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hT : ∀ θ, |T θ| < 1) (hcont : Continuous T)
    (θs d : ℝ) (hd : HasDerivAt T d θs)
    (hzero : ∀ (α θ0 : ℝ) (S : Finset ℝ), (∀ θ ∈ S, θ ∈ Set.Ico θ0 (θ0 + 2 * π)) → 2 * n < S.card →
      (∀ θ ∈ S, T θ = Real.sin (n * (θ - α))) → ∀ θ, T θ = Real.sin (n * (θ - α))) :
    d ≤ n * √(1 - T θs ^ 2) := by
  by_contra hcon
  push Not at hcon
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hTs := abs_lt.mp (hT θs)
  set φ := Real.arcsin (T θs) with hφ
  have hφlo : -(π / 2) < φ := Real.neg_pi_div_two_lt_arcsin.mpr hTs.1
  have hφhi : φ < π / 2 := Real.arcsin_lt_pi_div_two.mpr hTs.2
  have hcosφ : Real.cos φ = √(1 - T θs ^ 2) := Real.cos_arcsin _
  set α := θs - φ / n with hα
  set g : ℝ → ℝ := fun θ => Real.sin (n * (θ - α)) - T θ with hg
  have hgc : Continuous g := by
    simp only [hg]; exact (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub hcont
  have hgs : g θs = 0 := by
    simp only [hg, hα]
    rw [show (n : ℝ) * (θs - (θs - φ / n)) = φ by field_simp; ring, hφ, Real.sin_arcsin hTs.1.le hTs.2.le]
    ring
  have hgd : HasDerivAt g (n * Real.cos φ - d) θs := by
    have h1 : HasDerivAt (fun θ : ℝ => (n : ℝ) * (θ - α)) (n * 1) θs :=
      ((hasDerivAt_id θs).sub_const α).const_mul (n : ℝ)
    have h2 := (h1.sin).sub hd
    have hx : (n : ℝ) * (θs - α) = φ := by simp only [hα]; field_simp; ring
    simp only [hg]
    convert h2 using 1
    rw [hx]; ring
  have hgd0 : (n : ℝ) * Real.cos φ - d < 0 := by rw [hcosφ]; linarith
  -- extrema of sin(n(θ-α))
  set e : ℕ → ℝ := fun k => α + (2 * (k : ℝ) - 1) * π / (2 * n) with he
  have hse : ∀ k : ℕ, Real.sin (n * (e k - α)) = -(-1) ^ k := by
    intro k
    simp only [he]
    rw [show (n : ℝ) * (α + (2 * (k : ℝ) - 1) * π / (2 * n) - α) = (k : ℝ) * π - π / 2 by field_simp; ring,
      Real.sin_sub_pi_div_two, Real.cos_nat_mul_pi]
  have hge : ∀ k : ℕ, g (e k) = -(-1) ^ k - T (e k) := by intro k; simp only [hg]; rw [hse]
  have hestep : ∀ k : ℕ, e k < e (k + 1) := by
    intro k; simp only [he]; push_cast
    have : 0 < π / n := div_pos Real.pi_pos hn0
    have : (2 * ((k : ℝ) + 1) - 1) * π / (2 * n) = (2 * (k : ℝ) - 1) * π / (2 * n) + π / n := by field_simp; ring
    linarith
  have he0 : e 0 < θs := by
    simp only [he, hα]; push_cast
    have : -(π / 2) / n < φ / n := div_lt_div_of_pos_right hφlo hn0
    have : (2 * (0 : ℝ) - 1) * π / (2 * n) = -(π / 2) / n := by field_simp; ring
    linarith
  have he1 : θs < e 1 := by
    simp only [he, hα]; push_cast
    have : φ / n < (π / 2) / n := div_lt_div_of_pos_right hφhi hn0
    have : (2 * (1 : ℝ) - 1) * π / (2 * n) = (π / 2) / n := by field_simp; ring
    linarith
  obtain ⟨y1, y2, hy1L, hy1x, hy2x, hy2R, hgy1, hgy2⟩ := sign_near g θs _ (e 0) (e 1) hgd hgd0 hgs he0 he1
  set a : ℕ → ℝ := fun i => if i = 0 then e 0 else if i = 1 then y1 else if i = 2 then y2 else e (i - 2) with ha
  have hT' : ∀ θ, -1 < T θ ∧ T θ < 1 := fun θ => abs_lt.mp (hT θ)
  have hpow : ∀ k : ℕ, (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := fun k => neg_one_pow_eq_or ℝ k
  have hinc : ∀ j < 2 * n + 2, a j < a (j + 1) := by
    intro j _
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
    · subst h; simp [ha]; exact hy1L
    · subst h; simp [ha]; linarith
    · subst h; simp [ha]; exact hy2R
    · simp only [ha, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j + 1 ≠ 0 by omega,
        show j + 1 ≠ 1 by omega, show j + 1 ≠ 2 by omega, ite_false]
      rw [show j + 1 - 2 = (j - 2) + 1 by omega]; exact hestep _
  have hsgn : ∀ j < 2 * n + 2, g (a j) * g (a (j + 1)) < 0 := by
    intro j _
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
    · subst h; simp only [ha, ite_true, show (0 + 1 : ℕ) = 1 from rfl, show (1 : ℕ) ≠ 0 by omega]
      simp only [ite_false, ite_true]
      rw [hge 0]; have := hT' (e 0); simp at *; nlinarith
    · subst h; simp [ha]; nlinarith
    · subst h; simp only [ha, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_true, ite_false,
        show (2 + 1 : ℕ) ≠ 0 by omega, show (2 + 1 : ℕ) ≠ 1 by omega, show (2 + 1 : ℕ) ≠ 2 by omega]
      rw [show 2 + 1 - 2 = 1 by omega, hge 1]; have := hT' (e 1); simp at *; nlinarith
    · simp only [ha, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j + 1 ≠ 0 by omega,
        show j + 1 ≠ 1 by omega, show j + 1 ≠ 2 by omega, ite_false]
      rw [show j + 1 - 2 = (j - 2) + 1 by omega, hge, hge, pow_succ]
      have h1 := hT' (e (j - 2)); have h2 := hT' (e (j - 2 + 1))
      rcases hpow (j - 2) with hp | hp <;> rw [hp] <;> nlinarith
  obtain ⟨S, hScard, hS⟩ := card_zeros_of_alternating g hgc a (2 * n + 2) hinc hsgn
  have ha0 : a 0 = e 0 := by simp [ha]
  have haend : a (2 * n + 2) = e 0 + 2 * π := by
    simp only [ha, show 2 * n + 2 ≠ 0 by omega, show 2 * n + 2 ≠ 1 by omega, show 2 * n + 2 ≠ 2 by omega, ite_false]
    rw [show 2 * n + 2 - 2 = 2 * n by omega]; simp only [he]; push_cast; field_simp; ring
  have hall := hzero α (e 0) S
    (fun θ hθ => by have := hS θ hθ; rw [ha0, haend] at this; exact ⟨this.1.le, this.2.1⟩)
    (by omega)
    (fun θ hθ => by have := (hS θ hθ).2.2; simp only [hg] at this; linarith)
  have h1 := hall (e 1)
  rw [hse 1] at h1
  have := hT' (e 1)
  simp at h1; linarith


/-- **Bernstein's inequality** on `[-1,1]`: `|p'(x)|·√(1-x²) ≤ n·M` when `deg p ≤ n` and `|p| ≤ M` on `[-1,1]`. -/
theorem bernstein (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| * √(1 - x ^ 2) ≤ n * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 ⟨by norm_num, le_rfl⟩)
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have : p.derivative = 0 := derivative_of_natDegree_zero (by omega)
    simp [this]
  -- for every λ > M: |sin θ · p'(cos θ)| ≤ n λ
  have key : ∀ lam : ℝ, M < lam → ∀ θ : ℝ, |p.derivative.eval (Real.cos θ) * Real.sin θ| ≤ n * lam := by
    intro lam hlam θ
    have hlam0 : 0 < lam := by linarith
    set T : ℝ → ℝ := fun θ => p.eval (Real.cos θ) / lam with hTdef
    have hT : ∀ θ, |T θ| < 1 := by
      intro θ
      simp only [hTdef, abs_div, abs_of_pos hlam0]
      rw [div_lt_one hlam0]
      exact (hM _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans_lt hlam
    have hcont : Continuous T := ((Polynomial.continuous p).comp Real.continuous_cos).div_const lam
    have hder : ∀ θ, HasDerivAt T (p.derivative.eval (Real.cos θ) * -Real.sin θ / lam) θ := by
      intro θ
      exact (((Polynomial.hasDerivAt p (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))).div_const lam
    have hzero : ∀ (α θ0 : ℝ) (S : Finset ℝ), (∀ θ ∈ S, θ ∈ Set.Ico θ0 (θ0 + 2 * Real.pi)) → 2 * n < S.card →
        (∀ θ ∈ S, T θ = Real.sin (n * (θ - α))) → ∀ θ, T θ = Real.sin (n * (θ - α)) :=
      fun α θ0 S hS hc hz => trig_eq_of_many_zeros p n hp lam α θ0 S hS hc hz
    have hsq : ∀ θ, √(1 - T θ ^ 2) ≤ 1 := fun θ => Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (T θ)])
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have up : ∀ θ, p.derivative.eval (Real.cos θ) * -Real.sin θ / lam ≤ n := by
      intro θ
      have := bernstein_step T n hn hT hcont θ _ (hder θ) hzero
      calc _ ≤ n * √(1 - T θ ^ 2) := this
        _ ≤ n * 1 := by gcongr; exact hsq θ
        _ = n := mul_one _
    have u1 := up θ
    have u2 := up (-θ)
    rw [Real.cos_neg, Real.sin_neg, neg_neg] at u2
    rw [div_le_iff₀ hlam0] at u1 u2
    rw [abs_le]; constructor <;> nlinarith
  -- at x = cos (arccos x)
  have hx1 := hx.1; have hx2 := hx.2
  have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  have hs : Real.sin (Real.arccos x) = √(1 - x ^ 2) := Real.sin_arccos x
  have hsq0 : 0 ≤ √(1 - x ^ 2) := Real.sqrt_nonneg _
  have hfin : ∀ ε > 0, |p.derivative.eval x| * √(1 - x ^ 2) ≤ n * M + n * ε := by
    intro ε hε
    have := key (M + ε) (by linarith) (Real.arccos x)
    rw [hc, hs, abs_mul, abs_of_nonneg hsq0] at this
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_forall_pos_le_add
  intro ε hε
  have := hfin (ε / n) (div_pos hε hn')
  rw [mul_div_cancel₀ _ hn'.ne'] at this
  exact this

end NS

#print axioms NS.bernstein

import Mathlib

/-!
# Nisan–Szegedy: `bs(f) ≤ 2 deg(f)²` (and `(1 - 2ε)·bs ≤ 2 deg_ε²`, `deg_ε(OR_n)` lower bound) on Mathlib alone

The chain is Bernstein, then Schur (interpolation at the Chebyshev roots), then Markov `|p'| ≤ n²M`, then the univariate
Ehlich–Zeller step `(1-2ε)B ≤ 2d²`, then Minsky–Papert block symmetrization (`SDeg.symmetrize`, `sdeg_eval`).
Self-contained; standard axioms only. Claude (Anthropic), Dec 13 2026, for the PNP swarm.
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


open Polynomial Finset Lagrange


open Polynomial Real Finset Lagrange

/-- Angles and nodes. -/
noncomputable def ang (n k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * π / (2 * n)
noncomputable def cn (n k : ℕ) : ℝ := Real.cos (ang n k)

lemma ang_pos {n k : ℕ} (hn : 0 < n) : 0 < ang n k := by
  unfold ang; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma ang_lt_pi {n k : ℕ} (hk : k < n) : ang n k < π := by
  unfold ang
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_lt_iff₀ (by positivity)]
  have : (2 * (k : ℝ) + 1) < 2 * n := by exact_mod_cast (show 2 * k + 1 < 2 * n by omega)
  nlinarith [Real.pi_pos]

lemma ang_strictMono {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i < j) : ang n i < ang n j := by
  unfold ang
  have : (0 : ℝ) < n := by exact_mod_cast hn
  apply div_lt_div_of_pos_right _ (by positivity)
  have : (i : ℝ) < j := by exact_mod_cast hij
  nlinarith [Real.pi_pos]

lemma cn_lt {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i < j) (hj : j < n) : cn n j < cn n i :=
  Real.cos_lt_cos_of_nonneg_of_le_pi (ang_pos hn).le (ang_lt_pi hj).le (ang_strictMono hn hij)

lemma cn_injOn {n : ℕ} (hn : 0 < n) : Set.InjOn (cn n) (range n) := by
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (cn_lt hn h hj).ne' hij
  · exact (cn_lt hn h hi).ne hij

lemma cn_le_first {n k : ℕ} (hn : 0 < n) (hk : k < n) : cn n k ≤ cn n 0 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h]
  · exact (cn_lt hn h hk).le

lemma sin_ang_pos {n k : ℕ} (hk : k < n) : 0 < Real.sin (ang n k) :=
  Real.sin_pos_of_pos_of_lt_pi (ang_pos (by omega)) (ang_lt_pi hk)

lemma sqrt_one_sub_cn_sq {n k : ℕ} (hk : k < n) : √(1 - cn n k ^ 2) = Real.sin (ang n k) := by
  unfold cn
  rw [show 1 - Real.cos (ang n k) ^ 2 = Real.sin (ang n k) ^ 2 by rw [Real.sin_sq]]
  exact Real.sqrt_sq (sin_ang_pos hk).le

/-- `T_n = 2^(n-1) · nodal`. -/
lemma T_eq_nodal {n : ℕ} (hn : 0 < n) :
    Chebyshev.T ℝ (n : ℤ) = C (2 ^ (n - 1)) * nodal (range n) (cn n) := by
  have hroots := Chebyshev.roots_T_real n
  have himg : (range n).image (fun k : ℕ => Real.cos ((2 * k + 1) * π / (2 * n))) = (range n).image (cn n) := by
    rfl
  have hcard : Multiset.card (Chebyshev.T ℝ (n : ℤ)).roots = (Chebyshev.T ℝ (n : ℤ)).natDegree := by
    rw [hroots, himg, Chebyshev.natDegree_T, Int.natAbs_natCast, Finset.card_val,
      Finset.card_image_of_injOn (cn_injOn hn), card_range]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast, hroots, himg] at h
  rw [← h, nodal_eq]
  congr 1
  rw [← Finset.prod_eq_multiset_prod (s := (range n).image (cn n)) (f := fun a => X - C a),
    Finset.prod_image (fun i hi j hj hij => cn_injOn hn hi hj hij)]

/-- `|T_n'(x_k)| · sin θ_k = n`. -/
lemma abs_derivT_node {n k : ℕ} (hk : k < n) :
    |(derivative (Chebyshev.T ℝ (n : ℤ))).eval (cn n k)| * Real.sin (ang n k) = n := by
  have hs := sin_ang_pos hk
  rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
  have hU := Chebyshev.U_real_cos (ang n k) ((n : ℤ) - 1)
  have hsin : Real.sin (((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * ang n k) = Real.cos (k * π) := by
    rw [show ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * ang n k = k * π + π / 2 by
      unfold ang; have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      push_cast; field_simp; ring]
    exact Real.sin_add_pi_div_two _
  unfold cn
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_assoc]
  rw [show |eval (Real.cos (ang n k)) (Chebyshev.U ℝ ((n : ℤ) - 1))| * Real.sin (ang n k)
      = |eval (Real.cos (ang n k)) (Chebyshev.U ℝ ((n : ℤ) - 1)) * Real.sin (ang n k)| by
      rw [abs_mul, abs_of_pos hs]] at *
  rw [hU, hsin, Real.cos_nat_mul_pi]
  simp

/-- Right end: for `x` right of every node (and `x ≤ 1`), `|q(x)| ≤ n`. -/
lemma schur_right (q : ℝ[X]) (n : ℕ) (hn : 0 < n) (hq : q.natDegree ≤ n - 1)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| * √(1 - x ^ 2) ≤ 1)
    (x : ℝ) (hx0 : cn n 0 < x) (hx1 : x ≤ 1) : |q.eval x| ≤ n := by
  classical
  set s := range n with hsdef
  set v := cn n with hvdef
  have hinj : Set.InjOn v s := cn_injOn hn
  have hdeg : q.degree < #s := by
    rw [hsdef, card_range]
    calc q.degree ≤ q.natDegree := degree_le_natDegree
      _ < n := by exact_mod_cast (show q.natDegree < n by omega)
  have hxnode : ∀ i ∈ s, x ≠ v i := by
    intro i hi; have := cn_le_first hn (mem_range.mp hi); simp only [hvdef]; intro he; rw [he] at hx0; linarith
  have hxpos : ∀ i ∈ s, 0 < x - v i := by
    intro i hi; have := cn_le_first hn (mem_range.mp hi); simp only [hvdef]; linarith
  have hint : q.eval x = (nodal s v).eval x * ∑ i ∈ s, nodalWeight s v i * (x - v i)⁻¹ * q.eval (v i) := by
    conv_lhs => rw [eq_interpolate hinj hdeg]
    exact eval_interpolate_not_at_node _ hxnode
  have hTn := T_eq_nodal hn
  have h2pos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  -- derivative of nodal at nodes, in terms of T
  have hdT : derivative (Chebyshev.T ℝ (n : ℤ)) = C (2 ^ (n - 1)) * derivative (nodal s v) := by
    rw [hTn, derivative_C_mul]
  have hw : ∀ i ∈ s, |nodalWeight s v i * q.eval (v i)| ≤ 2 ^ (n - 1) / n := by
    intro i hi
    have hik := mem_range.mp hi
    have hsn := sin_ang_pos hik
    have hD := abs_derivT_node hik
    rw [hdT, eval_mul, eval_C, abs_mul, abs_of_pos h2pos] at hD
    rw [nodalWeight_eq_eval_derivative_nodal hi, abs_mul, abs_inv]
    have hqv := h (v i) ⟨by simp only [hvdef, cn]; exact Real.neg_one_le_cos _, by simp only [hvdef, cn]; exact Real.cos_le_one _⟩
    rw [hvdef, sqrt_one_sub_cn_sq hik] at hqv
    set D := |(derivative (nodal s v)).eval (cn n i)| with hDdef
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hDpos : 0 < D := by
      by_contra hle; push Not at hle
      have : D = 0 := le_antisymm hle (abs_nonneg _)
      rw [this] at hD; simp at hD; linarith
    simp only [hvdef]
    rw [inv_mul_le_iff₀ hDpos]
    have key : D * (2 ^ (n - 1) / n) = 1 / Real.sin (ang n i) := by
      field_simp
      linear_combination hD
    rw [key, le_div_iff₀ hsn]
    exact hqv
  -- nodal(x) > 0 and nodal'(x) = nodal(x) · Σ (x - v i)⁻¹
  have hnodpos : 0 < (nodal s v).eval x := by
    rw [eval_nodal]; exact prod_pos (fun i hi => hxpos i hi)
  have hnodder : (derivative (nodal s v)).eval x = (nodal s v).eval x * ∑ i ∈ s, (x - v i)⁻¹ := by
    rw [derivative_nodal, eval_finsetSum, mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    have := congrArg (eval x) (nodal_eq_mul_nodal_erase (v := v) hi)
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    rw [this]; field_simp [(hxpos i hi).ne']
  -- |T'(x)| ≤ n²
  have hTder : |(derivative (Chebyshev.T ℝ (n : ℤ))).eval x| ≤ (n : ℝ) ^ 2 := by
    have := Chebyshev.abs_iterate_derivative_T_real_le (n : ℤ) 1 (x := x) (by
      rw [abs_le]; constructor
      · have := cn_le_first hn (show 0 < n from hn); have : -1 ≤ cn n 0 := Real.neg_one_le_cos _; linarith
      · exact hx1)
    simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one] at this
    push_cast at this; linarith [this]
  rw [hdT, eval_mul, eval_C, abs_mul, abs_of_pos h2pos, hnodder, abs_mul, abs_of_pos hnodpos] at hTder
  have hsumpos : 0 ≤ ∑ i ∈ s, (x - v i)⁻¹ := sum_nonneg (fun i hi => (inv_pos.mpr (hxpos i hi)).le)
  rw [abs_of_nonneg hsumpos] at hTder
  rw [hint, abs_mul, abs_of_pos hnodpos]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (nodal s v).eval x * |∑ i ∈ s, nodalWeight s v i * (x - v i)⁻¹ * q.eval (v i)|
      ≤ (nodal s v).eval x * ∑ i ∈ s, (2 ^ (n - 1) / n) * (x - v i)⁻¹ := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
        rw [show nodalWeight s v i * (x - v i)⁻¹ * q.eval (v i) = (nodalWeight s v i * q.eval (v i)) * (x - v i)⁻¹ by ring,
          abs_mul, abs_of_pos (inv_pos.mpr (hxpos i hi))]
        exact mul_le_mul_of_nonneg_right (hw i hi) (inv_pos.mpr (hxpos i hi)).le
    _ = (2 ^ (n - 1) * ((nodal s v).eval x * ∑ i ∈ s, (x - v i)⁻¹)) / n := by rw [← mul_sum]; ring
    _ ≤ (n : ℝ) ^ 2 / n := by gcongr
    _ = n := by field_simp

/-- Middle: between the extreme nodes, `√(1-x²) ≥ sin(π/2n) ≥ 1/n`. -/
lemma schur_mid (q : ℝ[X]) (n : ℕ) (hn : 0 < n)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| * √(1 - x ^ 2) ≤ 1)
    (x : ℝ) (hx : |x| ≤ cn n 0) : |q.eval x| ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hang : ang n 0 = π / (2 * n) := by unfold ang; simp
  have h0 : 0 ≤ ang n 0 := (ang_pos hn).le
  have hpi2 : ang n 0 ≤ π / 2 := by
    rw [hang, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin : 1 / (n : ℝ) ≤ Real.sin (ang n 0) := by
    have := Real.mul_le_sin h0 hpi2
    rw [hang] at this ⊢
    calc 1 / (n : ℝ) = 2 / π * (π / (2 * n)) := by field_simp
      _ ≤ _ := this
  have hc0 : 0 ≤ cn n 0 := (abs_nonneg x).trans hx
  have hxI : x ∈ Set.Icc (-1 : ℝ) 1 := by
    have : cn n 0 ≤ 1 := Real.cos_le_one _
    constructor <;> linarith [abs_le.mp (hx.trans this)]
  have hsq : Real.sin (ang n 0) ≤ √(1 - x ^ 2) := by
    rw [show Real.sin (ang n 0) = √(1 - cn n 0 ^ 2) from (sqrt_one_sub_cn_sq hn).symm]
    apply Real.sqrt_le_sqrt
    have : x ^ 2 ≤ cn n 0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    linarith
  have hroot : 1 / (n : ℝ) ≤ √(1 - x ^ 2) := hsin.trans hsq
  have hrpos : 0 < √(1 - x ^ 2) := lt_of_lt_of_le (by positivity) hroot
  have hh := h x hxI
  have : |q.eval x| ≤ 1 / √(1 - x ^ 2) := by rw [le_div_iff₀ hrpos]; exact hh
  calc |q.eval x| ≤ 1 / √(1 - x ^ 2) := this
    _ ≤ 1 / (1 / (n : ℝ)) := by gcongr
    _ = n := by field_simp

/-- **Schur's inequality.** -/
theorem schur (q : ℝ[X]) (n : ℕ) (hn : 0 < n) (hq : q.natDegree ≤ n - 1)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| * √(1 - x ^ 2) ≤ 1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ n := by
  intro x hx
  rcases lt_or_ge (cn n 0) x with hr | hr
  · exact schur_right q n hn hq h x hr hx.2
  rcases lt_or_ge x (-cn n 0) with hl | hl
  · -- reflect
    set r : ℝ[X] := q.comp (-X) with hrdef
    have hrdeg : r.natDegree ≤ n - 1 := by
      calc r.natDegree ≤ q.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
        _ ≤ (n - 1) * 1 := by gcongr; simp
        _ = n - 1 := mul_one _
    have hrh : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |r.eval y| * √(1 - y ^ 2) ≤ 1 := by
      intro y hy
      rw [hrdef, eval_comp]; simp only [eval_neg, eval_X]
      have := h (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rwa [neg_sq] at this
    have := schur_right r n hn hrdeg hrh (-x) (by linarith) (by linarith [hx.1])
    rw [hrdef, eval_comp] at this; simp only [eval_neg, eval_X, neg_neg] at this
    exact this
  · exact schur_mid q n hn h x (abs_le.mpr ⟨hl, hr⟩)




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



/-- **Markov brothers' inequality (exact constant).** If `deg P ≤ n` and `|P| ≤ M` on `[-1,1]`, then `|P'| ≤ n² M` there.
Bernstein (`|P'|·√(1-x²) ≤ n M`) feeds Schur (applied to `P'/(n M)`). -/
theorem markov (P : ℝ[X]) (n : ℕ) (hdeg : P.natDegree ≤ n) (M : ℝ)
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |P.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : P.derivative = 0 := Polynomial.derivative_of_natDegree_zero (by omega)
    rw [this]; simp
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  set M' := M + δ / (n : ℝ) ^ 2 with hM'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM'pos : 0 < M' := by rw [hM']; positivity
  have hM'' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M' := fun y hy =>
    (hM y hy).trans (by rw [hM']; have : 0 ≤ δ / (n : ℝ) ^ 2 := by positivity
                        linarith)
  set q : ℝ[X] := Polynomial.C (1 / (n * M')) * P.derivative with hq
  have hqdeg : q.natDegree ≤ n - 1 := by
    rw [hq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_derivative_le P).trans (by omega)
  have hqeval : ∀ y, q.eval y = P.derivative.eval y / (n * M') := by
    intro y; rw [hq, Polynomial.eval_mul, Polynomial.eval_C]; ring
  have hqb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| * √(1 - y ^ 2) ≤ 1 := by
    intro y hy
    have hb := bernstein P n hdeg M' hM'' y hy
    rw [hqeval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * M'), div_mul_eq_mul_div,
      div_le_one (by positivity)]
    exact hb
  have hs := schur q n hn hqdeg hqb x hx
  rw [hqeval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * M'), div_le_iff₀ (by positivity)] at hs
  calc |P.derivative.eval x| ≤ n * (n * M') := hs
    _ = (n : ℝ) ^ 2 * M + δ := by rw [hM']; field_simp

/-- **Univariate Ehlich–Zeller bound (Nisan–Szegedy constant).** deg q ≤ d, values at 0..B in [-ε, 1+ε],
|q(1) - q(0)| ≥ 1 - 2ε  ⇒  (1 - 2ε)·B ≤ 2 d². -/
theorem ehlich_zeller (q : Polynomial ℝ) (d B : ℕ) (hq : q.natDegree ≤ d) (ε : ℝ) (hB : 0 < B) (hε : 0 ≤ ε)
    (hgrid : ∀ k : ℕ, k ≤ B → -ε ≤ q.eval (k : ℝ) ∧ q.eval (k : ℝ) ≤ 1 + ε)
    (hjump : 1 - 2 * ε ≤ |q.eval 1 - q.eval 0|) :
    (1 - 2 * ε) * (B : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have h := discreteR q ((d : ℝ) ^ 2) (by positivity) B ε hB hε hgrid hjump ?_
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
  have hmk := markov P d hPdeg M hPb y hyI
  have hPd : P.derivative.eval y = (B : ℝ) / 2 * q.derivative.eval x := by
    rw [hP, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_comp,
      Polynomial.eval_mul, Polynomial.eval_comp, hlineval]
    have : lin.derivative = Polynomial.C ((B : ℝ) / 2) := by rw [hlin]; simp
    rw [this, Polynomial.eval_C]
    congr 2; rw [hy]; field_simp; ring
  rw [hPd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) / 2)] at hmk
  rw [show 2 * (d : ℝ) ^ 2 / B * M = ((d : ℝ) ^ 2 * M) / ((B : ℝ) / 2) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith


open Finset


end NS

namespace NS

open Finset

section SDeg

variable {B : ℕ}

/-- Subset-degree. -/
def SDeg (h : Finset (Fin B) → ℝ) (e : ℕ) : Prop :=
  ∃ α : Finset (Fin B) → ℝ, (∀ V : Finset (Fin B), e < V.card → α V = 0) ∧
    ∀ T, h T = ∑ V : Finset (Fin B), α V * (if V ⊆ T then 1 else 0)

lemma SDeg.mono {h : Finset (Fin B) → ℝ} {e e' : ℕ} (hh : SDeg h e) (hle : e ≤ e') : SDeg h e' := by
  obtain ⟨α, hα, hT⟩ := hh
  exact ⟨α, fun V hV => hα V (lt_of_le_of_lt hle hV), hT⟩

lemma SDeg.const (c : ℝ) (e : ℕ) : SDeg (B := B) (fun _ => c) e := by
  refine ⟨fun V => if V = ∅ then c else 0, fun V hV => ?_, fun T => ?_⟩
  · have : V ≠ ∅ := by rintro rfl; simp at hV
    simp [this]
  · simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin B))]
    simp

lemma SDeg.mem (j : Fin B) : SDeg (B := B) (fun T => if j ∈ T then 1 else 0) 1 := by
  refine ⟨fun V => if V = {j} then 1 else 0, fun V hV => ?_, fun T => ?_⟩
  · have : V ≠ {j} := by rintro rfl; simp at hV
    simp [this]
  · simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ ({j} : Finset (Fin B))]
    simp

lemma SDeg.add {h g : Finset (Fin B) → ℝ} {e : ℕ} (hh : SDeg h e) (hg : SDeg g e) :
    SDeg (fun T => h T + g T) e := by
  obtain ⟨α, hα, hT⟩ := hh
  obtain ⟨β, hβ, hT'⟩ := hg
  refine ⟨fun V => α V + β V, fun V hV => by simp [hα V hV, hβ V hV], fun T => ?_⟩
  simp only []
  rw [hT, hT', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun V _ => by ring)

lemma SDeg.smul {h : Finset (Fin B) → ℝ} {e : ℕ} (c : ℝ) (hh : SDeg h e) :
    SDeg (fun T => c * h T) e := by
  obtain ⟨α, hα, hT⟩ := hh
  refine ⟨fun V => c * α V, fun V hV => by simp [hα V hV], fun T => ?_⟩
  simp only []
  rw [hT, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun V _ => by ring)

lemma SDeg.mul {h g : Finset (Fin B) → ℝ} {e e' : ℕ} (hh : SDeg h e) (hg : SDeg g e') :
    SDeg (fun T => h T * g T) (e + e') := by
  classical
  obtain ⟨α, hα, hT⟩ := hh
  obtain ⟨β, hβ, hT'⟩ := hg
  refine ⟨fun U => ∑ V : Finset (Fin B), ∑ W : Finset (Fin B), if V ∪ W = U then α V * β W else 0,
    fun U hU => ?_, fun T => ?_⟩
  · refine Finset.sum_eq_zero (fun V _ => Finset.sum_eq_zero (fun W _ => ?_))
    split_ifs with hVW
    · have hc : U.card ≤ V.card + W.card := hVW ▸ Finset.card_union_le V W
      by_cases hV : e < V.card
      · simp [hα V hV]
      · have hW : e' < W.card := by omega
        simp [hβ W hW]
    · rfl
  · show h T * g T = _
    rw [hT, hT', Finset.sum_mul_sum]
    symm
    calc ∑ U, (∑ V, ∑ W, if V ∪ W = U then α V * β W else 0) * (if U ⊆ T then (1:ℝ) else 0)
        = ∑ U, ∑ V, ∑ W, (if V ∪ W = U then α V * β W * (if U ⊆ T then (1:ℝ) else 0) else 0) := by
          refine sum_congr rfl fun U _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun V _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun W _ => ?_
          split_ifs <;> simp
      _ = ∑ V, ∑ W, ∑ U, (if V ∪ W = U then α V * β W * (if U ⊆ T then (1:ℝ) else 0) else 0) := by
          rw [sum_comm]; refine sum_congr rfl fun V _ => ?_; rw [sum_comm]
      _ = ∑ V, ∑ W, (α V * if V ⊆ T then (1:ℝ) else 0) * (β W * if W ⊆ T then (1:ℝ) else 0) := by
          refine sum_congr rfl fun V _ => sum_congr rfl fun W _ => ?_
          rw [sum_ite_eq]; simp only [mem_univ, ite_true, union_subset_iff]
          by_cases h1 : V ⊆ T <;> by_cases h2 : W ⊆ T <;> simp [h1, h2]

lemma SDeg.prod {ι : Type*} (s : Finset ι) (h : ι → Finset (Fin B) → ℝ) (e : ι → ℕ)
    (hh : ∀ i ∈ s, SDeg (h i) (e i)) : SDeg (fun T => ∏ i ∈ s, h i T) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SDeg.const (B := B) 1 0
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact SDeg.mul (hh a (Finset.mem_insert_self a s)) (ih (fun i hi => hh i (Finset.mem_insert_of_mem hi)))

lemma SDeg.sum {ι : Type*} (s : Finset ι) (h : ι → Finset (Fin B) → ℝ) (e : ℕ)
    (hh : ∀ i ∈ s, SDeg (h i) e) : SDeg (fun T => ∑ i ∈ s, h i T) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SDeg.const (B := B) 0 e
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact SDeg.add (hh a (Finset.mem_insert_self a s)) (ih (fun i hi => hh i (Finset.mem_insert_of_mem hi)))

lemma SDeg.ite_mem (j : Fin B) (a b : ℝ) : SDeg (B := B) (fun T => if j ∈ T then a else b) 1 := by
  have := SDeg.add (SDeg.const (B := B) b 1) (SDeg.smul (a - b) (SDeg.mem j))
  have he : (fun T : Finset (Fin B) => b + (a - b) * (if j ∈ T then (1 : ℝ) else 0)) = (fun T : Finset (Fin B) => if j ∈ T then a else b) := by
    funext T; split_ifs <;> ring
  rw [he] at this; exact this

/-- The number of `k`-subsets containing `V`. -/
lemma card_superset (V : Finset (Fin B)) (k : ℕ) (hVk : V.card ≤ k) :
    ((powersetCard k (univ : Finset (Fin B))).filter (fun T => V ⊆ T)).card = (B - V.card).choose (k - V.card) := by
  classical
  have hcard : (univ \ V : Finset (Fin B)).card = B - V.card := by
    rw [card_sdiff_of_subset (subset_univ V), card_univ, Fintype.card_fin]
  rw [← hcard, ← card_powersetCard]
  refine Finset.card_bij' (fun T _ => T \ V) (fun W _ => W ∪ V) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powersetCard] at hT ⊢
    refine ⟨sdiff_subset_sdiff (subset_univ T) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1.2]
  · intro W hW
    simp only [mem_filter, mem_powersetCard] at hW ⊢
    have hd : Disjoint W V := by
      rw [Finset.disjoint_left]; intro a ha haV; have := hW.1 ha; simp [haV] at this
    refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hW.2]; omega
  · intro T hT
    simp only [mem_filter] at hT
    exact sdiff_union_of_subset hT.2
  · intro W hW
    simp only [mem_powersetCard] at hW
    have hd : Disjoint W V := by
      rw [Finset.disjoint_left]; intro a ha haV; have := hW.1 ha; simp [haV] at this
    exact union_sdiff_cancel_right hd

lemma sum_ind_superset (V : Finset (Fin B)) (k : ℕ) (hk : k ≤ B) :
    (B.descFactorial V.card : ℝ) * ∑ T ∈ powersetCard k (univ : Finset (Fin B)), (if V ⊆ T then (1 : ℝ) else 0)
      = (k.descFactorial V.card : ℝ) * (B.choose k : ℝ) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hVk : V.card ≤ k
  · rw [card_superset V k hVk]
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have := Nat.choose_mul (n := B) (k := k) (s := V.card) hVk
    have hc : ((B.choose k * k.choose V.card : ℕ) : ℝ) = ((B.choose V.card * (B - V.card).choose (k - V.card) : ℕ) : ℝ) := by
      rw [this]
    push_cast at hc ⊢
    linear_combination (V.card.factorial : ℝ) * hc.symm
  · push Not at hVk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hVk]
    have : ((powersetCard k (univ : Finset (Fin B))).filter (fun T => V ⊆ T)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hVT
      have := card_le_card hVT
      rw [(mem_powersetCard.mp hT).2] at this; omega
    rw [this]; simp

/-- **Symmetrization**: the `k`-subset sums of an `SDeg ≤ e` function are `C(B,k)·Q(k)`. -/
theorem SDeg.symmetrize {h : Finset (Fin B) → ℝ} {e : ℕ} (hh : SDeg h e) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ e ∧
      ∀ k ≤ B, Q.eval (k : ℝ) * (B.choose k : ℝ) = ∑ T ∈ powersetCard k (univ : Finset (Fin B)), h T := by
  classical
  obtain ⟨α, hα, hT⟩ := hh
  refine ⟨∑ V : Finset (Fin B), Polynomial.C (α V / B.descFactorial V.card) * descPochhammer ℝ V.card, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun V _ => ?_)
    by_cases hV : e < V.card
    · simp [hα V hV]
    · push Not at hV
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℝ V.card).le.trans hV)
  · intro k hk
    simp_rw [hT]
    rw [Finset.sum_comm, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun V _ => ?_)
    rw [← Finset.mul_sum, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
    have hVB : V.card ≤ B := by simpa using card_le_univ V
    have hpos : (0 : ℝ) < B.descFactorial V.card := by
      exact_mod_cast Nat.descFactorial_pos.mpr hVB
    have := sum_ind_superset V k hk
    field_simp
    linear_combination (α V) * this.symm

end SDeg

section Flip

variable {n B : ℕ}

/-- 0/1 value of a bit. -/
def bv (b : Bool) : ℝ := if b then 1 else 0

lemma bv_pow (b : Bool) {k : ℕ} (hk : 0 < k) : bv b ^ k = bv b := by
  cases b <;> simp [bv, zero_pow hk.ne']

/-- Flip the blocks indexed by `T`. -/
def flipT (x₀ : Fin n → Bool) (S : Fin B → Finset (Fin n)) (T : Finset (Fin B)) : Fin n → Bool :=
  fun i => if ∃ j ∈ T, i ∈ S j then !(x₀ i) else x₀ i

lemma flipT_empty (x₀ : Fin n → Bool) (S : Fin B → Finset (Fin n)) : flipT x₀ S ∅ = x₀ := by
  funext i; simp [flipT]

lemma flipT_single (x₀ : Fin n → Bool) (S : Fin B → Finset (Fin n)) (j : Fin B) :
    flipT x₀ S {j} = fun i => if i ∈ S j then !(x₀ i) else x₀ i := by
  funext i; simp [flipT]

lemma sdeg_coord (x₀ : Fin n → Bool) (S : Fin B → Finset (Fin n))
    (hS : ∀ i j : Fin B, i ≠ j → Disjoint (S i) (S j)) (i : Fin n) :
    SDeg (fun T => bv (flipT x₀ S T i)) 1 := by
  classical
  by_cases hi : ∃ j, i ∈ S j
  · obtain ⟨j, hj⟩ := hi
    have key : ∀ T : Finset (Fin B), (∃ j' ∈ T, i ∈ S j') ↔ j ∈ T := by
      intro T; constructor
      · rintro ⟨j', hj'T, hij'⟩
        by_contra hne
        have hne' : j' ≠ j := by rintro rfl; exact hne hj'T
        exact Finset.disjoint_left.mp (hS j' j hne') hij' hj
      · intro hjT; exact ⟨j, hjT, hj⟩
    have := SDeg.ite_mem (B := B) j (bv (!(x₀ i))) (bv (x₀ i))
    convert this using 2 with T
    simp only [flipT]
    by_cases hjT : j ∈ T
    · rw [if_pos ((key T).mpr hjT), if_pos hjT]
    · rw [if_neg (fun h => hjT ((key T).mp h)), if_neg hjT]
  · push Not at hi
    have := SDeg.const (B := B) (bv (x₀ i)) 1
    convert this using 2 with T
    simp only [flipT]
    rw [if_neg]
    rintro ⟨j, _, hj⟩; exact hi j hj

/-- Evaluations of a degree-`d` polynomial at block flips have subset-degree `≤ d`. -/
theorem sdeg_eval (x₀ : Fin n → Bool) (S : Fin B → Finset (Fin n))
    (hS : ∀ i j : Fin B, i ≠ j → Disjoint (S i) (S j)) (P : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    SDeg (fun T => MvPolynomial.eval (fun i => bv (flipT x₀ S T i)) P) d := by
  classical
  simp_rw [MvPolynomial.eval_eq]
  refine SDeg.sum _ _ d (fun m hm => ?_)
  refine SDeg.smul _ ?_
  have hprod := SDeg.prod (B := B) m.support (fun i T => bv (flipT x₀ S T i) ^ m i) (fun _ => 1) (fun i hi => by
    have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have := sdeg_coord x₀ S hS i
    convert this using 2 with T
    exact bv_pow _ hpos)
  refine hprod.mono ?_
  have h1 : (∑ i ∈ m.support, (1 : ℕ)) ≤ ∑ i ∈ m.support, m i :=
    Finset.sum_le_sum (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have h2 : (∑ i ∈ m.support, m i) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  omega

end Flip


open Finset in
theorem ns_block_false (n d B : ℕ) (f : (Fin n → Bool) → Bool) (x₀ : Fin n → Bool)
    (S : Fin B → Finset (Fin n)) (P : MvPolynomial (Fin n) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hP : P.totalDegree ≤ d) (hS : ∀ i j : Fin B, i ≠ j → Disjoint (S i) (S j))
    (hfx : f x₀ = false)
    (hflip : ∀ j : Fin B, f (fun i => if i ∈ S j then !(x₀ i) else x₀ i) ≠ f x₀)
    (happrox : ∀ x : Fin n → Bool,
      |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P - (if f x then 1 else 0)| ≤ ε) :
    (1 - 2 * ε) * (B : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB; simp
  obtain ⟨Q, hQd, hQ⟩ := (sdeg_eval x₀ S hS P d hP).symmetrize
  set h : Finset (Fin B) → ℝ := fun T => MvPolynomial.eval (fun i => bv (flipT x₀ S T i)) P with hhdef
  have hval : ∀ T, |h T - (if f (flipT x₀ S T) then 1 else 0)| ≤ ε := by
    intro T; have := happrox (flipT x₀ S T); simpa [hhdef, bv] using this
  have hb : ∀ T, -ε ≤ h T ∧ h T ≤ 1 + ε := by
    intro T; have := abs_le.mp (hval T)
    split_ifs at this <;> constructor <;> linarith [this.1, this.2]
  have hcard : ∀ k, (powersetCard k (univ : Finset (Fin B))).card = B.choose k := by
    intro k; rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hgrid : ∀ k : ℕ, k ≤ B → -ε ≤ Q.eval (k : ℝ) ∧ Q.eval (k : ℝ) ≤ 1 + ε := by
    intro k hk
    have hc : (0 : ℝ) < B.choose k := by exact_mod_cast Nat.choose_pos hk
    have hs := hQ k hk
    have lo := Finset.card_nsmul_le_sum (powersetCard k (univ : Finset (Fin B))) h (-ε) (fun T _ => (hb T).1)
    have up := Finset.sum_le_card_nsmul (powersetCard k (univ : Finset (Fin B))) h (1 + ε) (fun T _ => (hb T).2)
    rw [hcard, nsmul_eq_mul, ← hs] at lo up
    constructor
    · by_contra hneg; push Not at hneg; nlinarith
    · by_contra hneg; push Not at hneg; nlinarith
  have hq0 : Q.eval 0 ≤ ε := by
    have hs := hQ 0 (Nat.zero_le B)
    rw [powersetCard_zero, sum_singleton, Nat.choose_zero_right] at hs
    have h0 := hval ∅
    rw [flipT_empty, hfx] at h0
    simp only [Nat.cast_zero, Nat.cast_one, mul_one, Bool.false_eq_true, ite_false, sub_zero] at hs h0
    rw [hs]; exact (abs_le.mp h0).2
  have hq1 : 1 - ε ≤ Q.eval 1 := by
    have hs := hQ 1 hB
    have lo := Finset.card_nsmul_le_sum (powersetCard 1 (univ : Finset (Fin B))) h (1 - ε) (fun T hT => by
      obtain ⟨j, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hT).2
      have h1 := hval {j}
      have hf : f (flipT x₀ S {j}) = true := by
        rw [flipT_single]; have := hflip j; rw [hfx] at this; simpa using this
      rw [hf] at h1; simp only [ite_true] at h1
      linarith [(abs_le.mp h1).1])
    rw [hcard, nsmul_eq_mul, ← hs, Nat.choose_one_right] at lo
    have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
    simp only [Nat.cast_one] at lo
    nlinarith
  have hjump : 1 - 2 * ε ≤ |Q.eval 1 - Q.eval 0| := by
    exact (by linarith : 1 - 2 * ε ≤ Q.eval 1 - Q.eval 0).trans (le_abs_self _)
  exact ehlich_zeller Q d B hQd ε hB hε (fun k hk => hgrid k hk) (by simpa using hjump)

/-- **Nisan–Szegedy (1994)**, block sensitivity vs. (approximate) degree, and the OR corollary. Self-contained. -/
theorem nisan_szegedy :
  (∀ (n d B : ℕ) (f : (Fin n → Bool) → Bool) (x₀ : Fin n → Bool)
    (S : Fin B → Finset (Fin n)) (P : MvPolynomial (Fin n) ℝ) (ε : ℝ),
    0 ≤ ε → ε < 1 / 2 → P.totalDegree ≤ d →
    (∀ i j : Fin B, i ≠ j → Disjoint (S i) (S j)) →
    (∀ j : Fin B, f (fun i => if i ∈ S j then !(x₀ i) else x₀ i) ≠ f x₀) →
    (∀ x : Fin n → Bool,
      |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P - (if f x then 1 else 0)| ≤ ε) →
    (1 - 2 * ε) * (B : ℝ) ≤ 2 * (d : ℝ) ^ 2) ∧
  (∀ (n d : ℕ) (P : MvPolynomial (Fin n) ℝ) (ε : ℝ),
    0 ≤ ε → ε < 1 / 2 → P.totalDegree ≤ d →
    (∀ x : Fin n → Bool,
      |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P -
        (if decide (∃ i : Fin n, x i = true) then (1 : ℝ) else 0)| ≤ ε) →
    (1 - 2 * ε) * (n : ℝ) ≤ 2 * (d : ℝ) ^ 2) := by
  have main : ∀ (n d B : ℕ) (f : (Fin n → Bool) → Bool) (x₀ : Fin n → Bool)
      (S : Fin B → Finset (Fin n)) (P : MvPolynomial (Fin n) ℝ) (ε : ℝ),
      0 ≤ ε → ε < 1 / 2 → P.totalDegree ≤ d →
      (∀ i j : Fin B, i ≠ j → Disjoint (S i) (S j)) →
      (∀ j : Fin B, f (fun i => if i ∈ S j then !(x₀ i) else x₀ i) ≠ f x₀) →
      (∀ x : Fin n → Bool,
        |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P - (if f x then 1 else 0)| ≤ ε) →
      (1 - 2 * ε) * (B : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    intro n d B f x₀ S P ε hε _ hP hS hflip happrox
    cases hfx : f x₀
    · exact ns_block_false n d B f x₀ S P ε hε hP hS hfx hflip happrox
    · refine ns_block_false n d B (fun x => !f x) x₀ S (1 - P) ε hε ?_ hS (by simp [hfx]) ?_ ?_
      · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        rw [MvPolynomial.totalDegree_one]; exact max_le (Nat.zero_le _) hP
      · intro j; have := hflip j; simpa using this
      · intro x
        have key : ∀ a c : ℝ, |a - c| ≤ ε → |1 - a - (1 - c)| ≤ ε := fun a c h => by
          rw [show 1 - a - (1 - c) = -(a - c) by ring, abs_neg]; exact h
        have hx : (if (!f x) = true then (1:ℝ) else 0) = 1 - (if f x = true then 1 else 0) := by
          cases f x <;> simp
        show |MvPolynomial.eval _ (1 - P) - (if (!f x) = true then (1:ℝ) else 0)| ≤ ε
        rw [hx, map_sub, map_one]
        exact key _ _ (happrox x)
  refine ⟨main, ?_⟩
  intro n d P ε hε hε2 hP happrox
  refine main n d n (fun x => decide (∃ i : Fin n, x i = true)) (fun _ => false) (fun j => {j}) P ε hε hε2 hP ?_ ?_ happrox
  · intro i j hij; exact Finset.disjoint_singleton.mpr hij
  · intro j; simp only [Finset.mem_singleton]; simp

/-- **Sensitivity ≤ 2·degree²** (Nisan–Szegedy), inline on `Fin n → Bool`: the number of sensitive coordinates of `f`
at any input is at most `2 d²` when a real polynomial of total degree `≤ d` represents `f` exactly on the cube. -/
theorem sens_le_two_deg_sq (n d : ℕ) (f : (Fin n → Bool) → Bool) (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ d)
    (hrep : ∀ x : Fin n → Bool, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) P = if f x then 1 else 0)
    (x₀ : Fin n → Bool) :
    ((Finset.univ.filter fun i => f (Function.update x₀ i (!(x₀ i))) ≠ f x₀).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
  classical
  set Sset := Finset.univ.filter fun i => f (Function.update x₀ i (!(x₀ i))) ≠ f x₀ with hSset
  set e := Sset.equivFin.symm
  have h := nisan_szegedy.1 n d Sset.card f x₀ (fun j => {(e j).val}) P 0 le_rfl (by norm_num) hP
    (fun i j hij => by
      rw [Finset.disjoint_singleton]
      intro heq; exact hij (e.injective (Subtype.ext heq)))
    (fun j => by
      have hmem : f (Function.update x₀ (e j).val (!(x₀ (e j).val))) ≠ f x₀ :=
        (Finset.mem_filter.mp (e j).property).2
      have hfun : (fun i => if i ∈ ({(e j).val} : Finset (Fin n)) then !(x₀ i) else x₀ i)
          = Function.update x₀ (e j).val (!(x₀ (e j).val)) := by
        funext i
        by_cases hi : i = (e j).val
        · subst hi; simp
        · simp [hi, Function.update_of_ne hi]
      rw [hfun]; exact hmem)
    (fun x => by rw [hrep x]; simp)
  simpa using h

end NS

#print axioms NS.nisan_szegedy
#print axioms NS.sens_le_two_deg_sq

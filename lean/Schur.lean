import Mathlib

/-!
# Schur's inequality: `deg q ≤ n-1`, `|q(x)|·√(1-x²) ≤ 1` on `[-1,1]` ⇒ `|q| ≤ n` on `[-1,1]`

Barycentric Lagrange interpolation at the roots `x_k = cos((2k+1)π/(2n))` of `T_n`
(`nodal = T_n / 2^(n-1)`, `|T_n'(x_k)| = n / sin θ_k`). For `x` right of all nodes this gives `|q(x)| ≤ T_n'(x)/n ≤ n`.
Between the extreme nodes, `√(1-x²) ≥ sin(π/2n) ≥ 1/n`. The left end follows by symmetry.
-/

namespace NS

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

end NS

#print axioms NS.schur

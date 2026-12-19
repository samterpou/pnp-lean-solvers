/-
Špalek's dual polynomial for OR (R. Špalek, "A dual polynomial for OR", arXiv:0803.4516), formalized.
Main theorem `SpalekOR.spalek_or`: for n ≥ 4, no real polynomial p of degree ≤ ⌊√n⌋ satisfies
|OR±(t) - p(t)| < 2/25 for all Hamming weights t = 0..n (OR± = +1 at 0, -1 elsewhere). Via Minsky–Papert this says
the (1/25)-approximate degree of OR_n (0/1 form) is > ⌊√n⌋. The paper's constant is 2/27; this proof gets 2/25.
Axioms: propext, Classical.choice, Quot.sound. No sorry.
Proof outline:
  (1) `dual_bound`    : LP duality (easy direction): Σ ψ F ≤ ε Σ |ψ| for ψ orthogonal to degree ≤ d.
  (2) `orth_binom`    : ψ t = (-1)^t C(n,t) P(t) is orthogonal to degree ≤ d when deg P + d < n (n-th forward difference).
  (3) P(x) = ∏_{i ∈ Z} (1 - x/i) on Z = {1..n} ∖ ({k² : k ≤ m} ∪ {2}), so P(0) = 1 and Σ ψ OR± = 2.
  (4) `key_identity`  : C(n,t)|P(t)| = 1 / ∏_{s ∈ S∖{t}} |1 - t/s| on the support (independent of n).
  (5) bounds          : t = 2 gives ≤ 12 (telescoping); t = k² gives ≤ 4/|k²-2|, using the exact formula
                        ∏_{j≠k} |1 - k²/j²| = (m-k)!(m+k)!/(2 m!²) and (m!)² ≤ (m-k)!(m+k)! (via choose_le_middle).
      Total Σ |ψ| ≤ 1 + 12 + 4 + 8 = 25.
Written by Claude (Anthropic) for the open-goat pnp swarm, 2026-12-19.
-/
import Mathlib

open Polynomial Finset BigOperators

namespace SpalekOR

/-- (1) LP duality, the easy direction. -/
theorem dual_bound (n d : ℕ) (ψ F : ℕ → ℝ)
    (horth : ∀ q : ℝ[X], q.natDegree ≤ d → ∑ t ∈ range (n + 1), ψ t * q.eval (t : ℝ) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) (ε : ℝ)
    (hε : ∀ t ∈ range (n + 1), |F t - p.eval (t : ℝ)| ≤ ε) :
    ∑ t ∈ range (n + 1), ψ t * F t ≤ ε * ∑ t ∈ range (n + 1), |ψ t| := by
  have h0 := horth p hp
  have : ∑ t ∈ range (n + 1), ψ t * F t = ∑ t ∈ range (n + 1), ψ t * (F t - p.eval (t : ℝ)) := by
    simp only [mul_sub, sum_sub_distrib, h0, sub_zero]
  rw [this, mul_sum]
  refine sum_le_sum fun t ht => ?_
  calc ψ t * (F t - p.eval (t : ℝ)) ≤ |ψ t * (F t - p.eval (t : ℝ))| := le_abs_self _
    _ = |ψ t| * |F t - p.eval (t : ℝ)| := abs_mul _ _
    _ ≤ |ψ t| * ε := mul_le_mul_of_nonneg_left (hε t ht) (abs_nonneg _)
    _ = ε * |ψ t| := mul_comm _ _

/-- The alternating binomial sum of a polynomial of degree < n vanishes (n-th forward difference). -/
theorem alt_binom_sum_eq_zero (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    ∑ t ∈ range (n + 1), ((-1 : ℝ) ^ t * (n.choose t : ℝ)) * q.eval (t : ℝ) = 0 := by
  have h := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (R := ℝ) hq
  have h2 := congrFun h 0
  rw [fwdDiff_iter_eq_sum_shift] at h2
  -- h2 : ∑ k ∈ range (n+1), ((-1)^(n-k) * n.choose k) • q.eval (0 + k • 1) = 0
  have key : ∀ k ∈ range (n + 1), ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * q.eval (k : ℝ)
      = (-1 : ℝ) ^ n * ((((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) : ℤ) • q.eval (0 + k • (1 : ℝ))) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    have : (-1 : ℝ) ^ n = (-1) ^ k * (-1) ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [this]
    have hsq : ((-1 : ℝ) ^ (n - k)) * ((-1) ^ (n - k)) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(q.eval (k : ℝ) * (n.choose k : ℝ) * (-1) ^ k)) * hsq
  rw [sum_congr rfl key, ← mul_sum]
  simp only [h2, Pi.zero_apply, mul_zero]

/-- (2) Orthogonality of ψ t = (-1)^t C(n,t) P(t) to every polynomial of degree ≤ d, if deg P + d < n. -/
theorem orth_binom (n d : ℕ) (P : ℝ[X]) (hP : P.natDegree + d < n) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∑ t ∈ range (n + 1), ((-1 : ℝ) ^ t * (n.choose t : ℝ) * P.eval (t : ℝ)) * q.eval (t : ℝ) = 0 := by
  have hdeg : (P * q).natDegree < n := lt_of_le_of_lt (natDegree_mul_le.trans (by omega)) hP
  have := alt_binom_sum_eq_zero n (P * q) hdeg
  rw [← this]; refine sum_congr rfl fun t _ => ?_
  rw [eval_mul]; ring

/-! ## Špalek's polynomial (normalized so that P(0) = 1) -/

/-- Support of the dual: the squares 1, 4, …, m² together with 2. -/
def S (m : ℕ) : Finset ℕ := (Icc 1 m).image (· ^ 2) ∪ {2}
/-- The zeros of P: every other point of {1..n}. -/
def Z (n m : ℕ) : Finset ℕ := Icc 1 n \ S m
/-- P(x) = ∏_{i ∈ Z} (1 - x/i). -/
noncomputable def P (n m : ℕ) : ℝ[X] := ∏ i ∈ Z n m, (C 1 - C (1 / (i : ℝ)) * X)

lemma P_eval (n m : ℕ) (x : ℝ) : (P n m).eval x = ∏ i ∈ Z n m, (1 - x / i) := by
  simp [P, eval_prod, div_eq_inv_mul]

lemma P_eval_zero (n m : ℕ) : (P n m).eval 0 = 1 := by simp [P_eval]

lemma P_eval_Z {n m t : ℕ} (ht : t ∈ Z n m) : (P n m).eval (t : ℝ) = 0 := by
  rw [P_eval]; apply prod_eq_zero ht
  have : (t : ℝ) ≠ 0 := by
    have := (mem_Icc.mp (mem_sdiff.mp ht).1).1; exact_mod_cast (by omega : t ≠ 0)
  field_simp; ring

lemma natDegree_P_le (n m : ℕ) : (P n m).natDegree ≤ (Z n m).card := by
  unfold P
  calc _ ≤ ∑ i ∈ Z n m, (C 1 - C (1 / (i : ℝ)) * X).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i ∈ Z n m, 1 := by
        refine sum_le_sum fun i _ => (natDegree_sub_le _ _).trans ?_
        rw [natDegree_C]; exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ = (Z n m).card := by simp

/-- The squares and 2 are m+1 distinct points of {1..n} when m = ⌊√n⌋ and n ≥ 4. -/
lemma two_not_sq (k : ℕ) : k ^ 2 ≠ 2 := by
  intro h
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp_all
  · nlinarith

lemma card_S (m : ℕ) : (S m).card = m + 1 := by
  unfold S
  rw [card_union_of_disjoint, card_image_of_injective _ (Nat.pow_left_injective (by norm_num)),
    Nat.card_Icc, card_singleton]
  · omega
  · rw [disjoint_singleton_right, mem_image]; rintro ⟨k, -, hk⟩; exact two_not_sq k hk

lemma S_subset (n : ℕ) (hn : 4 ≤ n) : S (Nat.sqrt n) ⊆ Icc 1 n := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
    refine mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
    calc k ^ 2 ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left hk2 2
      _ ≤ n := by rw [sq]; exact Nat.sqrt_le n
  · rw [mem_singleton.mp h]; exact mem_Icc.mpr ⟨by norm_num, by omega⟩

lemma card_Z (n : ℕ) (hn : 4 ≤ n) : (Z n (Nat.sqrt n)).card + Nat.sqrt n + 1 = n := by
  have hsub := S_subset n hn
  have h1 : (Z n (Nat.sqrt n)).card = n - (Nat.sqrt n + 1) := by
    unfold Z; rw [card_sdiff_of_subset hsub, Nat.card_Icc, card_S]; omega
  have h2 : Nat.sqrt n + 1 ≤ n := by
    have := card_le_card hsub; rw [card_S, Nat.card_Icc] at this; omega
  omega

/-- The dual weight. -/
noncomputable def ψ (n m : ℕ) (t : ℕ) : ℝ := (-1 : ℝ) ^ t * (n.choose t : ℝ) * (P n m).eval (t : ℝ)



lemma prod_Ico_sub (t : ℕ) : ∏ i ∈ Ico 1 t, (t - i) = ∏ i ∈ Ico 1 t, i := by
  apply prod_nbij' (fun i => t - i) (fun i => t - i) <;> intro a ha <;> simp only [mem_Ico] at ha ⊢ <;> omega

lemma lower_prod (t : ℕ) : ∏ i ∈ Ico 1 t, (((t : ℝ) - i) / i) = 1 := by
  rw [prod_div_distrib]
  have hcast : ∏ i ∈ Ico 1 t, ((t : ℝ) - i) = ((∏ i ∈ Ico 1 t, (t - i) : ℕ) : ℝ) := by
    push_cast [prod_natCast]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (by simp only [mem_Ico] at hi; omega)]
  rw [hcast, prod_Ico_sub, Nat.cast_prod, div_self]
  rw [prod_ne_zero_iff]; intro i hi; simp only [mem_Ico] at hi; exact_mod_cast (by omega : i ≠ 0)

lemma upper_prod (t n : ℕ) (h : t ≤ n) :
    ∏ i ∈ Ioc t n, (((i : ℝ) - t) / i) = 1 / (n.choose t : ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn, ih]
    have h1 := Nat.choose_mul_succ_eq n t
    have hc : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    have hc' : ((n + 1).choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h2 : (n.choose t : ℝ) * (n + 1) = ((n + 1).choose t : ℝ) * ((n : ℝ) + 1 - t) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h1; push_cast [Nat.cast_sub (by omega : t ≤ n + 1)] at this
      linarith
    push_cast
    field_simp
    linarith

/-- Claim A. -/
lemma prod_abs_one_sub (n t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ∏ i ∈ (Icc 1 n).erase t, |1 - (t : ℝ) / i| = 1 / (n.choose t : ℝ) := by
  have hset : (Icc 1 n).erase t = Ico 1 t ∪ Ioc t n := by
    ext i; simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
  have hdisj : Disjoint (Ico 1 t) (Ioc t n) := by
    rw [disjoint_left]; intro i h1 h2; simp only [mem_Ico, mem_Ioc] at h1 h2; omega
  rw [hset, prod_union hdisj, show (1 : ℝ) / (n.choose t : ℝ) =
      (∏ i ∈ Ico 1 t, (((t : ℝ) - i) / i)) * ∏ i ∈ Ioc t n, (((i : ℝ) - t) / i) by
    rw [lower_prod, upper_prod t n htn, one_mul]]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    simp only [mem_Ico] at hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hit : (i : ℝ) < t := by exact_mod_cast hi.2
    rw [abs_of_neg (by rw [sub_neg, one_lt_div hi0]; exact hit)]; field_simp; ring
  · refine prod_congr rfl fun i hi => ?_
    simp only [mem_Ioc] at hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hit : (t : ℝ) < i := by exact_mod_cast hi.1
    rw [abs_of_pos (by rw [sub_pos, div_lt_one hi0]; exact hit)]; field_simp


lemma abs_ψ (n m t : ℕ) : |ψ n m t| = (n.choose t : ℝ) * |(P n m).eval (t : ℝ)| := by
  simp [ψ, abs_mul, abs_pow]

/-- N2: C(n,t) |P(t)| · ∏_{s ∈ S∖{t}} |1 - t/s| = 1 for t in the support. -/
lemma key_identity (n : ℕ) (hn : 4 ≤ n) {t : ℕ} (ht : t ∈ S (Nat.sqrt n)) :
    (n.choose t : ℝ) * |(P n (Nat.sqrt n)).eval (t : ℝ)| *
      ∏ s ∈ (S (Nat.sqrt n)).erase t, |1 - (t : ℝ) / s| = 1 := by
  set m := Nat.sqrt n
  have hsub : S m ⊆ Icc 1 n := S_subset n hn
  have htI := mem_Icc.mp (hsub ht)
  have hset : (Icc 1 n).erase t = Z n m ∪ (S m).erase t := by
    ext i
    simp only [mem_erase, mem_union, Z, mem_sdiff]
    constructor
    · rintro ⟨hit, hi⟩
      by_cases hS : i ∈ S m
      · exact Or.inr ⟨hit, hS⟩
      · exact Or.inl ⟨hi, hS⟩
    · rintro (⟨hi, hS⟩ | ⟨hit, hS⟩)
      · exact ⟨fun h => hS (h ▸ ht), hi⟩
      · exact ⟨hit, hsub hS⟩
  have hdisj : Disjoint (Z n m) ((S m).erase t) := by
    rw [disjoint_left]; intro i h1 h2
    exact (mem_sdiff.mp h1).2 (mem_of_mem_erase h2)
  have hA := prod_abs_one_sub n t htI.1 htI.2
  rw [hset, prod_union hdisj] at hA
  have hP : ∏ i ∈ Z n m, |1 - (t : ℝ) / i| = |(P n m).eval (t : ℝ)| := by
    rw [P_eval, abs_prod]
  rw [hP] at hA
  have hc : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos htI.2).ne'
  rw [mul_assoc, hA]; field_simp

/-- N1: only the support {0} ∪ S contributes. -/
lemma sum_abs_ψ (n : ℕ) (hn : 4 ≤ n) :
    ∑ t ∈ range (n + 1), |ψ n (Nat.sqrt n) t| = 1 + ∑ t ∈ S (Nat.sqrt n), |ψ n (Nat.sqrt n) t| := by
  set m := Nat.sqrt n
  have hsub : S m ⊆ Icc 1 n := S_subset n hn
  have h0S : (0 : ℕ) ∉ S m := fun h => by have := (mem_Icc.mp (hsub h)).1; omega
  have hins : insert 0 (S m) ⊆ range (n + 1) := by
    intro x hx; rcases mem_insert.mp hx with rfl | h
    · simp
    · exact mem_range.mpr (by have := (mem_Icc.mp (hsub h)).2; omega)
  rw [← sum_subset hins, sum_insert h0S]
  · simp [abs_ψ, P_eval_zero]
  · intro x hx hnot
    have hx' : x ∈ Z n m := by
      simp only [mem_insert, not_or] at hnot
      simp only [Z, mem_sdiff, mem_Icc]
      exact ⟨⟨by omega, by have := mem_range.mp hx; omega⟩, hnot.2⟩
    simp [abs_ψ, P_eval_Z hx']



/-! ### The t = 2 product: ∏_{k=1}^m |1 - 2/k²| ≥ 1/12 -/

lemma G_bound (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) + 1) * (m + 2) / (12 * m * (m - 1)) ≤ ∏ k ∈ Icc 1 m, |1 - 2 / (k : ℝ) ^ 2| := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show Icc 1 2 = {1, 2} from rfl, prod_pair (by norm_num)]; norm_num
  | succ m hm ih =>
    rw [prod_Icc_succ_top (by omega)]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < ((m : ℝ) + 1) * (m + 2) / (12 * m * (m - 1)) := by
      apply div_pos <;> nlinarith
    have hfac : ((m : ℝ) - 1) * (m + 3) / ((m : ℝ) + 1) ^ 2 ≤ |1 - 2 / ((m + 1 : ℕ) : ℝ) ^ 2| := by
      push_cast
      have h1 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      rw [abs_of_pos (by rw [sub_pos, div_lt_one h1]; nlinarith)]
      rw [div_le_iff₀ h1]; field_simp; nlinarith
    have hfac0 : 0 ≤ ((m : ℝ) - 1) * (m + 3) / ((m : ℝ) + 1) ^ 2 := by
      apply div_nonneg <;> nlinarith
    calc (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) + 2) / (12 * (m + 1 : ℕ) * ((m + 1 : ℕ) - 1))
        = ((m : ℝ) + 1) * (m + 2) / (12 * m * (m - 1)) * (((m : ℝ) - 1) * (m + 3) / ((m : ℝ) + 1) ^ 2) := by
          push_cast
          have e1 : (m : ℝ) + 1 - 1 = m := by ring
          rw [e1, div_mul_div_comm]
          have d1 : (12 : ℝ) * (m + 1) * m ≠ 0 := by positivity
          have d2 : (12 : ℝ) * m * (m - 1) * ((m : ℝ) + 1) ^ 2 ≠ 0 :=
            (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by positivity)).ne'
          rw [div_eq_div_iff d1 d2]; ring
      _ ≤ (∏ k ∈ Icc 1 m, |1 - 2 / (k : ℝ) ^ 2|) * |1 - 2 / ((m + 1 : ℕ) : ℝ) ^ 2| :=
          mul_le_mul ih hfac hfac0 (le_trans hpos.le ih)

lemma G_ge (m : ℕ) (hm : 2 ≤ m) : (1 : ℝ) / 12 ≤ ∏ k ∈ Icc 1 m, |1 - 2 / (k : ℝ) ^ 2| := by
  refine le_trans ?_ (G_bound m hm)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith

/-! ### The t = k² product: ∏_{j ≤ m, j ≠ k} |1 - k²/j²| = (m-k)!(m+k)!/(2 m!²) ≥ 1/2 -/

lemma A_formula (k L : ℕ) :
    (∏ j ∈ Ico 1 (L + 1), (((k : ℝ) + j) / j)) * ((k.factorial : ℝ) * (L.factorial : ℝ)) = ((k + L).factorial : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_Ico_succ_top (by omega), show k + (L + 1) = (k + L) + 1 by ring, Nat.factorial_succ (k + L),
      Nat.factorial_succ L]
    push_cast
    have hL : (L : ℝ) + 1 ≠ 0 := by positivity
    rw [← ih]; field_simp; ring

lemma H_base (k : ℕ) (hk : 1 ≤ k) :
    (∏ j ∈ (Icc 1 k).erase k, |1 - (k : ℝ) ^ 2 / (j : ℝ) ^ 2|) * (2 * ((k.factorial : ℝ)) ^ 2)
      = ((k - k).factorial : ℝ) * ((k + k).factorial : ℝ) := by
  have hset : (Icc 1 k).erase k = Ico 1 k := by ext j; simp only [mem_erase, mem_Icc, mem_Ico]; omega
  rw [hset]
  have hsplit : ∀ j ∈ Ico 1 k, |1 - (k : ℝ) ^ 2 / (j : ℝ) ^ 2| = (((k : ℝ) - j) / j) * (((k : ℝ) + j) / j) := by
    intro j hj; simp only [mem_Ico] at hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hjk : (j : ℝ) < k := by exact_mod_cast hj.2
    rw [abs_of_neg]
    · field_simp; ring
    · rw [sub_neg, one_lt_div (by positivity)]; nlinarith
  rw [prod_congr rfl hsplit, prod_mul_distrib, lower_prod, one_mul]
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  have hA := A_formula (L + 1) L
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
    show L + 1 + (L + 1) = (L + 1 + L) + 1 by ring, Nat.factorial_succ (L + 1 + L), Nat.cast_mul, ← hA,
    Nat.factorial_succ L]
  push_cast; ring

lemma H_formula (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∏ j ∈ (Icc 1 m).erase k, |1 - (k : ℝ) ^ 2 / (j : ℝ) ^ 2|) * (2 * ((m.factorial : ℝ)) ^ 2)
      = ((m - k).factorial : ℝ) * ((m + k).factorial : ℝ) := by
  induction m, hkm using Nat.le_induction with
  | base => exact H_base k hk
  | succ m hkm ih =>
    have hset : (Icc 1 (m + 1)).erase k = insert (m + 1) ((Icc 1 m).erase k) := by
      ext j; simp only [mem_erase, mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ (Icc 1 m).erase k := by simp
    rw [hset, prod_insert hnot]
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hfac : |1 - (k : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2| * ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1 - k) * ((m : ℝ) + 1 + k) := by
      rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith)]
      field_simp; ring
    rw [show m + 1 - k = (m - k) + 1 by omega, show m + 1 + k = (m + k) + 1 by ring,
      Nat.factorial_succ (m - k), Nat.factorial_succ (m + k), Nat.factorial_succ m]
    push_cast [Nat.cast_sub hkm]
    linear_combination ((∏ j ∈ (Icc 1 m).erase k, |1 - (k : ℝ) ^ 2 / (j : ℝ) ^ 2|) * 2 * ((m.factorial : ℝ)) ^ 2) * hfac
      + (((m : ℝ) + 1 - k) * ((m : ℝ) + 1 + k)) * ih

lemma lemma4 (m k : ℕ) (hkm : k ≤ m) :
    ((m.factorial : ℝ)) ^ 2 ≤ ((m - k).factorial : ℝ) * ((m + k).factorial : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m - k ≤ 2 * m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - (m - k) = m + k by omega] at h1
  rw [show 2 * m - m = m by omega] at h2
  have hle : (2 * m).choose (m - k) ≤ (2 * m).choose m := by
    have := Nat.choose_le_middle (m - k) (2 * m); rwa [show 2 * m / 2 = m by omega] at this
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have key : m.factorial * m.factorial ≤ (m - k).factorial * (m + k).factorial := by
    by_contra hcon; push Not at hcon
    have : (2 * m).choose (m - k) * ((m - k).factorial * (m + k).factorial)
        < (2 * m).choose m * (m.factorial * m.factorial) := by
      calc (2 * m).choose (m - k) * ((m - k).factorial * (m + k).factorial)
          ≤ (2 * m).choose m * ((m - k).factorial * (m + k).factorial) := Nat.mul_le_mul_right _ hle
        _ < (2 * m).choose m * (m.factorial * m.factorial) := Nat.mul_lt_mul_of_pos_left hcon hpos
    rw [← mul_assoc, ← mul_assoc, h1, h2] at this; exact lt_irrefl _ this
  rw [sq]; exact_mod_cast key

lemma H_ge (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (1 : ℝ) / 2 ≤ ∏ j ∈ (Icc 1 m).erase k, |1 - (k : ℝ) ^ 2 / (j : ℝ) ^ 2| := by
  have hf := H_formula m k hk hkm
  have h4 := lemma4 m k hkm
  have hpos : (0 : ℝ) < 2 * ((m.factorial : ℝ)) ^ 2 := by positivity
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  nlinarith

/-! ### Telescoping tail: Σ_{k=2}^m 8/(k(k-1)) ≤ 8 -/
lemma tail_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Icc 2 m, (8 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 8 - 8 / m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (m : ℝ) ≠ 0 := by linarith
    push_cast
    rw [show (m : ℝ) + 1 - 1 = m by ring]
    field_simp; ring


/-! ### Assembling the norm bound -/

lemma S_eq_insert (m : ℕ) : S m = insert 2 ((Icc 1 m).image (· ^ 2)) := by
  unfold S; rw [union_comm, insert_eq]

lemma two_nmem (m : ℕ) : 2 ∉ (Icc 1 m).image (· ^ 2) := by
  rw [mem_image]; rintro ⟨k, -, hk⟩; exact two_not_sq k hk

lemma sq_inj : Function.Injective (fun k : ℕ => k ^ 2) := Nat.pow_left_injective (by norm_num)

lemma psi_le (n : ℕ) (hn : 4 ≤ n) {t : ℕ} (ht : t ∈ S (Nat.sqrt n)) {L : ℝ} (hL : 0 < L)
    (hprod : L ≤ ∏ s ∈ (S (Nat.sqrt n)).erase t, |1 - (t : ℝ) / s|) : |ψ n (Nat.sqrt n) t| ≤ 1 / L := by
  have h := key_identity n hn ht
  rw [← abs_ψ] at h
  rw [le_div_iff₀ hL]
  nlinarith [abs_nonneg (ψ n (Nat.sqrt n) t)]

lemma psi_two (n : ℕ) (hn : 4 ≤ n) : |ψ n (Nat.sqrt n) 2| ≤ 12 := by
  set m := Nat.sqrt n
  have hm : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  have h2 : 2 ∈ S m := by rw [S_eq_insert]; exact mem_insert_self _ _
  have := psi_le n hn h2 (L := 1 / 12) (by norm_num) (by
    rw [S_eq_insert, erase_insert (two_nmem m), prod_image (fun a _ b _ h => sq_inj h)]
    have := G_ge m hm; push_cast; exact this)
  simpa using this

lemma psi_sq (n : ℕ) (hn : 4 ≤ n) {k : ℕ} (hk : k ∈ Icc 1 (Nat.sqrt n)) :
    |ψ n (Nat.sqrt n) (k ^ 2)| ≤ 2 / |1 - (k : ℝ) ^ 2 / 2| := by
  set m := Nat.sqrt n
  obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
  have hkS : k ^ 2 ∈ S m := by rw [S_eq_insert]; exact mem_insert_of_mem (mem_image_of_mem _ hk)
  have hne : (k : ℝ) ^ 2 ≠ 2 := by exact_mod_cast two_not_sq k
  have hA : 0 < |1 - (k : ℝ) ^ 2 / 2| := abs_pos.mpr (by intro h; apply hne; linarith)
  have := psi_le n hn hkS (L := |1 - (k : ℝ) ^ 2 / 2| * (1 / 2)) (by positivity) (by
    rw [S_eq_insert, erase_insert_of_ne (fun h => two_not_sq k h.symm), ← image_erase sq_inj,
      prod_insert (by rw [mem_image]; rintro ⟨j, -, hj⟩; exact two_not_sq j hj),
      prod_image (fun a _ b _ h => sq_inj h)]
    push_cast
    exact mul_le_mul_of_nonneg_left (H_ge m k hk1 hkm) (abs_nonneg _))
  calc |ψ n m (k ^ 2)| ≤ 1 / (|1 - (k : ℝ) ^ 2 / 2| * (1 / 2)) := this
    _ = 2 / |1 - (k : ℝ) ^ 2 / 2| := by field_simp

lemma term_bound (k : ℕ) (hk : 2 ≤ k) : 2 / |1 - (k : ℝ) ^ 2 / 2| ≤ 8 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_of_neg (by nlinarith), div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

/-- (3) The analytic heart: Σ_t C(n,t)|P(t)| ≤ 25. -/
lemma norm_le (n : ℕ) (hn : 4 ≤ n) :
    ∑ t ∈ range (n + 1), |ψ n (Nat.sqrt n) t| ≤ 25 := by
  set m := Nat.sqrt n
  have hm : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  rw [sum_abs_ψ n hn, S_eq_insert, sum_insert (two_nmem m), sum_image (fun a _ b _ h => sq_inj h)]
  have hsq : ∑ k ∈ Icc 1 m, |ψ n m (k ^ 2)| ≤ 12 := by
    rw [show Icc 1 m = insert 1 (Icc 2 m) by ext j; simp only [mem_insert, mem_Icc]; omega,
      sum_insert (by simp)]
    have h1 : |ψ n m (1 ^ 2)| ≤ 4 := by
      have := psi_sq n hn (k := 1) (mem_Icc.mpr ⟨le_refl _, by omega⟩); norm_num at this ⊢; linarith
    have hrest : ∑ k ∈ Icc 2 m, |ψ n m (k ^ 2)| ≤ ∑ k ∈ Icc 2 m, (8 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
      sum_le_sum fun k hk => (psi_sq n hn (mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega,
        (mem_Icc.mp hk).2⟩)).trans (term_bound k (mem_Icc.mp hk).1)
    rw [tail_sum m (by omega)] at hrest
    have : (0 : ℝ) ≤ 8 / m := by positivity
    linarith
  have := psi_two n hn
  linarith

/-- OR in ±1 form: +1 on weight 0 (false), -1 elsewhere. -/
def ORpm (t : ℕ) : ℝ := if t = 0 then 1 else -1

/-- **Špalek's theorem.** No real polynomial of degree ≤ ⌊√n⌋ approximates OR_n (±1 form) on the weights
0..n to within less than 2/25. (Paper: 2/27, i.e. the 1/14-approximate degree of OR is ≥ √n.) -/
theorem spalek_or (n : ℕ) (hn : 4 ≤ n) (p : ℝ[X]) (hp : p.natDegree ≤ Nat.sqrt n) (ε : ℝ)
    (hε : ∀ t ∈ range (n + 1), |ORpm t - p.eval (t : ℝ)| ≤ ε) : 2 / 25 ≤ ε := by
  set m := Nat.sqrt n
  have hdeg : (P n m).natDegree + m < n := by
    have h1 : (Z n m).card + m + 1 = n := card_Z n hn
    have h2 := natDegree_P_le n m; omega
  have horth : ∀ q : ℝ[X], q.natDegree ≤ m →
      ∑ t ∈ range (n + 1), ψ n m t * q.eval (t : ℝ) = 0 := fun q hq => orth_binom n m _ hdeg q hq
  have hdual := dual_bound n m (ψ n m) ORpm horth p hp ε hε
  -- Σ ψ ORpm = 2 ψ(0) - Σ ψ = 2
  have hsum0 : ∑ t ∈ range (n + 1), ψ n m t = 0 := by
    have := horth 1 (by simp); simpa using this
  have hcorr : ∑ t ∈ range (n + 1), ψ n m t * ORpm t = 2 := by
    have h : ∀ t ∈ range (n + 1), ψ n m t * ORpm t = 2 * (if t = 0 then ψ n m t else 0) - ψ n m t := by
      intro t _; unfold ORpm; split_ifs <;> ring
    rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_ite_eq' (range (n + 1)) 0, hsum0]
    simp [ψ, P_eval_zero]
  have hnorm := norm_le n hn
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 (by simp))
  rw [hcorr] at hdual
  nlinarith

end SpalekOR

#print axioms SpalekOR.spalek_or

import Mathlib

/-!
# Block symmetrization (Minsky–Papert) for Nisan–Szegedy

`SDeg h e`: a function of a set `T ⊆ Fin B` that is a combination of `[V ⊆ T]` with `|V| ≤ e`.
Such functions, summed over the `k`-subsets, become `C(B,k)·Q(k)` for one real polynomial `Q` of degree `≤ e`.
Polynomials evaluated at block flips `x₀ ⊕ ⋃_{j∈T} S j` have `SDeg ≤ totalDegree`.
-/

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

end NS

import Mathlib

/-!
# Interval matrices are totally unimodular

Rows are integer intervals `[l i, r i]`, columns carry integer positions `p j`;
the entry is `1` when the position lies in the interval and `0` otherwise.
(This covers the consecutive-ones / interval-network matrices of Arkin–Silverberg
packing LPs; no sortedness, injectivity or nonemptiness is assumed.)
-/

open Matrix

/-- The interval matrix with row intervals `[l i, r i]` and column positions `p j`. -/
def intervalMatrix {m n : Type*} (l r : m → ℤ) (p : n → ℤ) : Matrix m n ℤ :=
  Matrix.of fun i j => if l i ≤ p j ∧ p j ≤ r i then 1 else 0

lemma det_intervalMatrix_mem (k : ℕ) :
    ∀ (l r p : Fin k → ℤ), (intervalMatrix l r p).det = 0 ∨
      (intervalMatrix l r p).det = 1 ∨ (intervalMatrix l r p).det = -1 := by
  induction k with
  | zero => intro l r p; right; left; simp
  | succ k ih =>
    intro l r p
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ p ⟨0, Finset.mem_univ _⟩
    set S := Finset.univ.filter (fun i => l i ≤ p j0 ∧ p j0 ≤ r i) with hS
    by_cases hne : S.Nonempty
    swap
    · left
      apply Matrix.det_eq_zero_of_column_eq_zero j0
      intro i
      have : i ∉ S := fun h => hne ⟨i, h⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [intervalMatrix, this]
    obtain ⟨i0, hi0S, hi0⟩ := Finset.exists_min_image S r hne
    have hi0' : l i0 ≤ p j0 ∧ p j0 ≤ r i0 := by simpa [hS] using hi0S
    -- new left ends: rows through p j0 other than i0 start after r i0
    let l' : Fin (k+1) → ℤ := fun i => if (l i ≤ p j0 ∧ p j0 ≤ r i) ∧ i ≠ i0 then r i0 + 1 else l i
    let c : Fin (k+1) → ℤ := fun i => if (l i ≤ p j0 ∧ p j0 ≤ r i) ∧ i ≠ i0 then 1 else 0
    have hl'0 : l' i0 = l i0 := by simp [l']
    have hdet : (intervalMatrix l r p).det = (intervalMatrix l' r p).det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_const c i0 (by simp [c])
      intro i j
      have hpj : p j0 ≤ p j := hj0 j (Finset.mem_univ _)
      simp only [intervalMatrix, Matrix.of_apply, hl'0]
      by_cases hc : (l i ≤ p j0 ∧ p j0 ≤ r i) ∧ i ≠ i0
      · have hri : r i0 ≤ r i := hi0 i (by simpa [hS] using hc.1)
        simp only [l', c, hc, ite_true]
        split_ifs <;> omega
      · simp only [l', c, hc, ite_false]
        split_ifs <;> omega
    -- column j0 of the new matrix is the unit vector at i0
    have hcol : ∀ i, intervalMatrix l' r p i j0 = if i = i0 then 1 else 0 := by
      intro i
      simp only [intervalMatrix, Matrix.of_apply, l']
      by_cases h : i = i0
      · subst h; simp [hi0']
      · simp only [h, ite_false, ne_eq, not_false_eq_true, and_true]
        split_ifs <;> omega
    rw [hdet, Matrix.det_succ_column _ j0, Finset.sum_eq_single i0]
    · rw [hcol i0, if_pos rfl, mul_one]
      have hsub : (intervalMatrix l' r p).submatrix i0.succAbove j0.succAbove =
          intervalMatrix (l' ∘ i0.succAbove) (r ∘ i0.succAbove) (p ∘ j0.succAbove) := by
        ext a b; simp [intervalMatrix]
      rw [hsub]
      rcases ih (l' ∘ i0.succAbove) (r ∘ i0.succAbove) (p ∘ j0.succAbove) with h | h | h <;>
        rw [h] <;> rcases neg_one_pow_eq_or ℤ ((i0 : ℕ) + (j0 : ℕ)) with hs | hs <;> rw [hs] <;> simp
    · intro i _ hi; rw [hcol i, if_neg hi]; simp
    · intro h; exact absurd (Finset.mem_univ i0) h

/-- **Interval matrices are totally unimodular.** -/
theorem intervalMatrix_isTotallyUnimodular {m n : Type*} (l r : m → ℤ) (p : n → ℤ) :
    (intervalMatrix l r p).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  have hsub : (intervalMatrix l r p).submatrix f g = intervalMatrix (l ∘ f) (r ∘ f) (p ∘ g) := by
    ext a b; simp [intervalMatrix]
  rw [hsub]
  rcases det_intervalMatrix_mem k (l ∘ f) (r ∘ f) (p ∘ g) with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

#print axioms intervalMatrix_isTotallyUnimodular

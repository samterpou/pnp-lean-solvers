import Mathlib
import OG.Sf4eea4cc490ddf54bf846c03f363fdfd

theorem OG.S9a511ec2d809c0981904d6dd4540a1ed : open Finset in
∀ (m e a t K : ℕ) (A : ℕ → Finset ℕ) (f p x b R : ℕ → ℕ) (S : ℕ → Finset ℕ),
let d := a+t
let full := fun x y : ℕ => (A x).filter (fun v => ∀ i ∈ Icc x y, v ∈ A i)
let run := fun (f : ℕ → ℕ) (S : ℕ → Finset ℕ) (u k : ℕ) =>
  ∀ i < m, f i < k ∧ S (f i) ⊆ A i ∧ m ≤ i + u + (S (f i)).card
let rank := fun (u : ℕ) (R : ℕ → ℕ) => Monotone R ∧ R 0 = 0 ∧
  ∀ x y : ℕ, x ≤ y → y < m → ∀ T : Finset ℕ, m ≤ x + u + T.card →
    (∀ i : ℕ, x ≤ i → i ≤ y → T ⊆ A i) → R (y+1) ≤ R x + 1
(∀ i < m, A i ⊆ Ico i m) →
(∀ x y : ℕ, x ≤ y → y < m → (A x ∩ A y).card ≤ (full x y).card + d) →
0 < K → 0 < t → t ≤ e → run f S e K → rank (e+a) R →
(x K = m ∧ ∀ i < K,
  x i ≤ p i ∧ p i ≤ b i ∧ b i < m ∧ f (x i) = f (p i) ∧ f (b i) = f (p i) ∧
  ∀ v < m, f v = f (p i) → x i ≤ v ∧ v ≤ b i) → (x 0 = 0 ∧ (∀ i < K, x i < x (i+1) ∧ x (i+1) ≤ b i + 1) ∧
  (∀ v < x 1, f v = f (p 0)) ∧
  (∀ i : ℕ, i+1 < K → b i < b (i+1) ∧ b i ≠ x (i+1) ∧
    ∀ v : ℕ, x (i+1) ≤ v → v < x (i+2) →
      f v = f (p (i+1)) ∨ (v ≤ b i ∧ f v = f (p i)))) →
x K ≤ x (K-1) + e + 1 ∧ R (x 1) ≤ 1 ∧
(∀ i : ℕ, i+1 < K → ∃ w : ℕ, w ≤ t ∧ R (x (i+2)) ≤ R (x (i+1)) + 1 + w ∧
    ((w = 0 ∧ x (i+1) ≤ x i + e + 1) ∨
     (w = 1 ∧ x (i+1) + (a+3) ≤ x i + e + 1) ∨
     (2 ≤ w ∧ x (i+1) + (e-t) + w ≤ x i + e + 1))) := by
  intro m e a t K A f p x b R S d full run rank H1 H2 hK ht hte hrun hrank hX hSt
  obtain ⟨hxK, hblk⟩ := hX
  obtain ⟨hx0, hinc, hfirst, hlink⟩ := hSt
  have hd : d = a + t := rfl
  obtain ⟨hRmono, hR0, hRstep⟩ := hrank
  have hrun' : ∀ i < m, f i < K ∧ S (f i) ⊆ A i ∧ m ≤ i + e + (S (f i)).card := hrun
  have hstep : ∀ i < m, R (i+1) ≤ R i + 1 := by
    intro i hi
    obtain ⟨_, hsub, hcard⟩ := hrun' i hi
    exact hRstep i i le_rfl hi (S (f i)) (by omega) (fun j h1 h2 => by
      have : j = i := le_antisymm h2 h1
      subst this; exact hsub)
  have hmono : ∀ j k, j ≤ k → k ≤ K → x j ≤ x k := by
    intro j k hjk hkK
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact le_trans (ih (by omega)) (le_of_lt (hinc k (by omega)).1)
  have hxm : ∀ j, j ≤ K → x j ≤ m := fun j hj => hxK ▸ hmono j K hj le_rfl
  refine ⟨?_, ?_, ?_⟩
  · -- final length bound from the last label
    have hK1 : K - 1 + 1 = K := by omega
    obtain ⟨hxp, hpb, hbm, hfx, hfb, -⟩ := hblk (K-1) (by omega)
    have hlast := (hinc (K-1) (by omega)).2
    rw [hK1, hxK] at hlast
    have hbeq : b (K-1) + 1 = m := by omega
    obtain ⟨-, -, hcx⟩ := hrun' (x (K-1)) (by omega)
    obtain ⟨-, hsb, -⟩ := hrun' (b (K-1)) hbm
    rw [hfx] at hcx
    rw [hfb] at hsb
    have hc : (S (f (p (K-1)))).card ≤ 1 := by
      calc (S (f (p (K-1)))).card ≤ (Finset.Ico (b (K-1)) m).card := Finset.card_le_card (hsb.trans (H1 _ hbm))
        _ = 1 := by rw [Nat.card_Ico]; omega
    rw [hxK]; omega
  · -- rank on the first segment
    have h01 : x 0 < x 1 := (hinc 0 hK).1
    rw [hx0] at h01
    have hx1m : x 1 ≤ m := hxm 1 hK
    have hf0 : f 0 = f (p 0) := hfirst 0 (by omega)
    obtain ⟨-, -, hc0⟩ := hrun' 0 (by omega)
    rw [hf0] at hc0
    have key := hRstep 0 (x 1 - 1) (Nat.zero_le _) (by omega) (S (f (p 0))) (by omega)
      (fun j _ hj => by
        have hfj : f j = f (p 0) := hfirst j (by omega)
        have := (hrun' j (by omega)).2.1
        rwa [hfj] at this)
    have e1 : x 1 - 1 + 1 = x 1 := by omega
    rw [e1, hR0] at key
    exact key
  · -- each middle label: the boundary lemma
    intro i hi
    obtain ⟨hxp, hpb, hbm, hfx, hfb, -⟩ := hblk i (by omega)
    obtain ⟨hxp', hpb', hbm', hfx', hfb', -⟩ := hblk (i+1) hi
    obtain ⟨hbb, hbne, hcov⟩ := hlink i hi
    have hxy := (hinc i (by omega)).1
    have hyb := (hinc i (by omega)).2
    have hyz := (hinc (i+1) hi).1
    have hzm : x (i+2) ≤ m := hxm (i+2) (by omega)
    obtain ⟨-, hPx, hcx⟩ := hrun' (x i) (by omega)
    rw [hfx] at hPx hcx
    obtain ⟨-, hPb, -⟩ := hrun' (b i) hbm
    rw [hfb] at hPb
    obtain ⟨-, hQx, hcy⟩ := hrun' (x (i+1)) (by omega)
    rw [hfx'] at hQx hcy
    obtain ⟨-, hQb, -⟩ := hrun' (b (i+1)) hbm'
    rw [hfb'] at hQb
    have hPI : (S (f (p i))) ⊆ Finset.Ico (b i) m := hPb.trans (H1 _ hbm)
    have hQI : (S (f (p (i+1)))) ⊆ Finset.Ico (b i) m := by
      intro v hv
      have := H1 _ hbm' (hQb hv)
      rw [Finset.mem_Ico] at this ⊢; omega
    have hU : ∀ j : ℕ, x i ≤ j → j ≤ b i → full (x i) (b i) ⊆ A j := by
      intro j h1 h2 v hv
      exact (Finset.mem_filter.mp hv).2 j (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hUc : m ≤ x i + (e + (a + t)) + (full (x i) (b i)).card := by
      have h2 := H2 (x i) (b i) (by omega) hbm
      have h3 : (S (f (p i))).card ≤ (A (x i) ∩ A (b i)).card := Finset.card_le_card (Finset.subset_inter hPx hPb)
      rw [hd] at h2
      omega
    have hcov' : ∀ j : ℕ, x (i+1) ≤ j → j < x (i+2) → (S (f (p (i+1)))) ⊆ A j ∨ (j ≤ b i ∧ (S (f (p i))) ⊆ A j) := by
      intro j h1 h2
      have hj := (hrun' j (by omega)).2.1
      rcases hcov j h1 h2 with h | ⟨h3, h⟩
      · left; rwa [h] at hj
      · right; exact ⟨h3, by rwa [h] at hj⟩
    exact OG.Sf4eea4cc490ddf54bf846c03f363fdfd m e a t (x i) (x (i+1)) (x (i+2)) (b i) A R (S (f (p i))) (S (f (p (i+1))))
      (full (x i) (b i)) ⟨hRmono, hR0, hRstep⟩ hstep ht hte hxy hyz hzm hbm hyb hbne hPI hQI hcx hcy
      hUc hU hcov'

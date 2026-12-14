import Mathlib
import OG.S0f50c88d51444593ece7c93009afc3d3
import OG.S940cac7486f3d86cf6fe0dc8b1ad4ad7
import OG.S531b458c4c9130cbe7816d0826406e59
import OG.S9a511ec2d809c0981904d6dd4540a1ed
import OG.S6c15d4028334bd413b41eaee8090ead7

theorem OG.Sd95b86f51c361dc4625c23cf34b6bfb7 : open Finset in
∀ (m e a t K j : ℕ) (A : ℕ → Finset ℕ),
let d := a+t
let full := fun x y : ℕ => (A x).filter (fun v => ∀ i ∈ Icc x y, v ∈ A i)
let run := fun (f : ℕ → ℕ) (S : ℕ → Finset ℕ) (u k : ℕ) =>
  ∀ i < m, f i < k ∧ S (f i) ⊆ A i ∧ m ≤ i + u + (S (f i)).card
let ok := fun (o : Bool) (u k : ℕ) =>
  ∃ (f : ℕ → ℕ) (S : ℕ → Finset ℕ), (o = true → Monotone f) ∧ run f S u k
(∀ i < m, A i ⊆ Ico i m) →
(∀ x y : ℕ, x ≤ y → y < m → (A x ∩ A y).card ≤ (full x y).card + d) →
0 < K → 0 < t → t ≤ e → ok false e K →
IsLeast {k : ℕ | ok true (e+d) k} K →
(∀ k : ℕ, ok true (e+a) k → K+j ≤ k) →
∃ h : ℕ, m + (j + h*(e-t) + (a+2)*(j-t*h)) ≤ K*(e+1) := by
  intro m e a t K j A d full run ok H1 H2 hK ht hte hokF hleast hlow
  obtain ⟨R1, -, hR1least, -, hmarks⟩ :=
    OG.S0f50c88d51444593ece7c93009afc3d3 m e d K A H2 hokF
  have hEq : R1 m = K := hR1least.unique hleast
  obtain ⟨f, p, S, hrun, hp, hord, hcov⟩ := hmarks hEq
  have hrun' : ∀ i < m, f i < K ∧ S (f i) ⊆ A i ∧ m ≤ i + e + (S (f i)).card := hrun
  obtain ⟨x, b, hblk, hstr⟩ := OG.S940cac7486f3d86cf6fe0dc8b1ad4ad7 m K p f hK ⟨hp, hord, hcov⟩
  have hA : ∀ i < m, m ≤ i + (e+a) + (A i).card := by
    intro i hi
    obtain ⟨-, hs, hc⟩ := hrun' i hi
    have := Finset.card_le_card hs
    omega
  obtain ⟨R, hR, hRleast⟩ := OG.S531b458c4c9130cbe7816d0826406e59 m (e+a) A hA
  have hKj : K + j ≤ R m := hlow _ hRleast.1
  obtain ⟨g1, g2, g3⟩ :=
    OG.S9a511ec2d809c0981904d6dd4540a1ed m e a t K A f p x b R S H1 H2 hK ht hte hrun hR hblk hstr
  exact OG.S6c15d4028334bd413b41eaee8090ead7 m e a t K j x R hK hte hstr.1 hblk.1 g1 g2 hKj g3

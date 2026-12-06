import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_550 : ∀ (n : ℕ) (w : Fin n → ℝ) (x y : Finset (Fin n)) (i : Fin n),
  (∀ k : Fin n, 0 < w k) → Antitone w →
  x \ y = {i} → ∑ k ∈ y, w k < ∑ k ∈ x, w k →
    ∀ j ∈ y \ x, i < j
 := by
  intro n w x y i hpos hanti hxy hlt j hj
  by_contra hij
  have hji : j ≤ i := le_of_not_gt hij
  have hwj : w i ≤ w j := hanti hji
  have e1 : x \ (x ∩ y) = x \ y := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have e2 : y \ (y ∩ x) = y \ x := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h1 := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : x ∩ y ⊆ x)
  have h2 := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : y ∩ x ⊆ y)
  rw [e1, hxy, Finset.sum_singleton] at h1
  rw [e2, Finset.inter_comm] at h2
  have h3 : w j ≤ ∑ k ∈ y \ x, w k := Finset.single_le_sum (fun k _ => (hpos k).le) hj
  linarith

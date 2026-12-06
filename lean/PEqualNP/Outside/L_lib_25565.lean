import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25565 : ∀ b n m : ℕ, 1 ≤ n →
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → u ≤ v + b) →
  ∀ i : ℕ, i ≤ n →
    ((Finset.range i).filter (fun u => ∃ v : ℕ, v < n ∧ i ≤ v ∧ PEqualNP.UniformTemplate.adj m u v = true)).card ≤ b
 := by
  intro b n m hn h i hi
  have hsym : ∀ u v : ℕ, PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
    intro u v
    simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx, min_comm, max_comm, bne_comm]
  have hsub : ((Finset.range i).filter (fun u => ∃ v : ℕ, v < n ∧ i ≤ v ∧ PEqualNP.UniformTemplate.adj m u v = true)) ⊆
      Finset.Ico (i - b) i := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hui, v, hvn, hiv, hadj⟩ := hu
    have := h v u hvn (by omega) (by rw [hsym]; exact hadj)
    simp only [Finset.mem_Ico]
    omega
  calc ((Finset.range i).filter (fun u => ∃ v : ℕ, v < n ∧ i ≤ v ∧ PEqualNP.UniformTemplate.adj m u v = true)).card
      ≤ (Finset.Ico (i - b) i).card := Finset.card_le_card hsub
    _ = i - (i - b) := Nat.card_Ico _ _
    _ ≤ b := by omega

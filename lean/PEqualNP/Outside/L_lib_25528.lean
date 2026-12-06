import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25528 : ∀ (n : ℕ) (D1 D : Fin n → Fin n → Bool) (p1 p ψ : Fin n → Fin n),
  (∀ u v : Fin n, p1 u = p1 v → p (ψ u) = p (ψ v)) →
  (∀ u v : Fin n, D1 u v = true → ∃ u' v' : Fin n, p u' = p (ψ u) ∧ p v' = p (ψ v) ∧ D u' v' = true) →
  ∀ c : Fin n → Fin 3, (∀ u v : Fin n, p u = p v → c u = c v) → (∀ u v : Fin n, D u v = true → c u ≠ c v) →
    (∀ u v : Fin n, p1 u = p1 v → c (ψ u) = c (ψ v)) ∧ (∀ u v : Fin n, D1 u v = true → c (ψ u) ≠ c (ψ v)) := by
  intro n D1 D p1 p ψ hp hD c hc hcD
  constructor
  · intro u v huv
    exact hc _ _ (hp u v huv)
  · intro u v huv
    obtain ⟨u', v', hu, hv, hd⟩ := hD u v huv
    have h1 := hc _ _ hu
    have h2 := hc _ _ hv
    have h3 := hcD u' v' hd
    rw [h1, h2] at h3
    exact h3

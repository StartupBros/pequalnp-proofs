import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25529 : ∀ (n : ℕ) (D1 D : Fin n → Fin n → Bool) (p1 p q : Fin n → Fin n),
  p = (fun u => q (p1 u)) → (∀ u v : Fin n, D1 u v = true → D u v = true) →
  let ψ : Fin n → Fin n := fun u => u
  (∀ u v : Fin n, p1 u = p1 v → p (ψ u) = p (ψ v)) ∧
    (∀ u v : Fin n, D1 u v = true → ∃ u' v' : Fin n, p u' = p (ψ u) ∧ p v' = p (ψ v) ∧ D u' v' = true) := by
  intro n D1 D p1 p q hp hD
  subst hp
  intro ψ
  constructor
  · intro u v huv
    show q (p1 u) = q (p1 v)
    rw [huv]
  · intro u v huv
    exact ⟨u, v, rfl, rfl, hD u v huv⟩

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25532 : ∀ (n : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (u v : Fin n),
  D u v = true → p u = p v →
  ∃ f : Fin 4 → Fin n, ∀ x y : Fin 4, x ≠ y → ∃ u' v' : Fin n, p u' = f x ∧ p v' = f y ∧ D u' v' = true := by
  intro n D p u v h hp
  exact ⟨fun _ => p u, fun x y _ => ⟨u, v, rfl, hp.symm, h⟩⟩

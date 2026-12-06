import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25570 : ∀ (n : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (x y : Fin n),
  (∀ u v : Fin n, D u v = D v u) →
  (∀ u : Fin n, p (p u) = p u) →
  p x = x → p y = y → x ≠ y →
  (∀ u v : Fin n, p u = x → p v = x → D u v = false) →
  (∀ u v : Fin n, p u = x → p v = y → D u v = false) →
  (∀ u v : Fin n, p u = x → D u v = true → ∃ u' v' : Fin n, p u' = y ∧ p v' = p v ∧ D u' v' = true) →
  let p' : Fin n → Fin n := fun u => if p u = x then y else p u
  let ψ : Fin n → Fin n := fun u => if p u = x then y else u;
  (∀ u v : Fin n, p' u = p' v → p (ψ u) = p (ψ v)) ∧
  (∀ u v : Fin n, D u v = true → ∃ u' v' : Fin n, p u' = p (ψ u) ∧ p v' = p (ψ v) ∧ D u' v' = true)
 := by
  intro n D p x y hsym hp hx hy hxy hxx hxy' hto p' ψ
  have hpψ : ∀ u, p (ψ u) = p' u := by
    intro u
    simp only [ψ, p']
    split_ifs with h
    · exact hy
    · rfl
  refine ⟨fun u v h => by rw [hpψ, hpψ]; exact h, ?_⟩
  intro u v huv
  rw [hpψ, hpψ]
  simp only [p']
  by_cases hu : p u = x <;> by_cases hv : p v = x
  · exact absurd (hxx u v hu hv) (by rw [huv]; simp)
  · simp only [hu, hv, if_true, if_false]
    exact hto u v hu huv
  · simp only [hu, hv, if_true, if_false]
    obtain ⟨a, b, ha, hb, hab⟩ := hto v u hv (by rw [hsym]; exact huv)
    exact ⟨b, a, hb, ha, by rw [hsym]; exact hab⟩
  · simp only [hu, hv, if_false]
    exact ⟨u, v, rfl, rfl, huv⟩

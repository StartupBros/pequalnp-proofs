import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25533 : ∀ (n : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b x y : Fin n),
  (∀ u v : Fin n, D u v = D v u) → D a b = false →
  D a x = true → D b x = true → D a y = true → D b y = true → D x y = true →
  let D' : Fin n → Fin n → Bool := fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v
  ∃ f : Fin 4 → Fin n, ∀ i j : Fin 4, i ≠ j → ∃ u v : Fin n, p u = f i ∧ p v = f j ∧ D' u v = true := by
  intro n D p a b x y hs hab hax hbx hay hby hxy D'
  have key : ∀ u v : Fin n, D u v = true → D' u v = true := by
    intro u v h
    simp only [D']
    split
    · rfl
    · exact h
  have hab' : D' a b = true := by simp [D']
  have hba' : D' b a = true := by simp [D']
  have hxa := (hs x a).trans hax
  have hxb := (hs x b).trans hbx
  have hya := (hs y a).trans hay
  have hyb := (hs y b).trans hby
  have hyx := (hs y x).trans hxy
  refine ⟨fun i => p (![a, b, x, y] i), ?_⟩
  intro i j hij
  refine ⟨![a, b, x, y] i, ![a, b, x, y] j, rfl, rfl, ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact hab'
    | exact hba'
    | exact key _ _ hax
    | exact key _ _ hxa
    | exact key _ _ hbx
    | exact key _ _ hxb
    | exact key _ _ hay
    | exact key _ _ hya
    | exact key _ _ hby
    | exact key _ _ hyb
    | exact key _ _ hxy
    | exact key _ _ hyx

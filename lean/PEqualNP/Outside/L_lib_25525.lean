import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25525 : ∀ (n r m : ℕ) (T : List PEqualNP.UniformTemplate.Rule) (s : List ℕ),
  PEqualNP.UniformTemplate.round n r m T s = s → ∀ k : ℕ, PEqualNP.UniformTemplate.iter n r m T k s = s := by
  intro n r m T s h k
  induction k with
  | zero => rfl
  | succ k ih =>
    show PEqualNP.UniformTemplate.iter n r m T k (PEqualNP.UniformTemplate.round n r m T s) = s
    rw [h]
    exact ih

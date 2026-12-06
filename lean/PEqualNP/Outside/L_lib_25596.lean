import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25596 : ∀ (C : ℕ) (d : ℕ → ℕ → Fin 3),
  ∃ col : ℕ → ℕ → Fin 3,
    (∀ i j : ℕ, i < 2 → j + 1 < C → col i j ≠ col i (j + 1)) ∧
    (∀ i j : ℕ, i + 1 < 2 → j < C → col i j ≠ col (i + 1) j) ∧
    (∀ i j : ℕ, i + 1 < 2 → j + 1 < C →
      (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
      (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))
 := by
  intro C d
  obtain ⟨y, hy⟩ : ∃ y : ℕ → Fin 3, ∀ j, y (j + 1) = y j + (if d 0 j = 2 then 2 else 1) :=
    ⟨fun j => Nat.rec (motive := fun _ => Fin 3) 0 (fun k acc => acc + (if d 0 k = 2 then 2 else 1)) j, fun j => rfl⟩
  refine ⟨fun i j => if i = 0 then y j else y j + 1, ?_, ?_, ?_⟩
  · intro i j hi hj
    beta_reduce
    rw [hy]
    generalize y j = a
    generalize d 0 j = e
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> revert a e <;> decide
  · intro i j hi hj
    obtain rfl : i = 0 := by omega
    beta_reduce
    generalize y j = a
    revert a
    decide
  · intro i j hi hj
    obtain rfl : i = 0 := by omega
    beta_reduce
    rw [hy]
    generalize y j = a
    generalize d 0 j = e
    revert a e
    decide

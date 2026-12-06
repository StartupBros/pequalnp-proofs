import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25599 : ∀ (n : ℕ) (adj : ℕ → ℕ → Bool),
  (∀ x y : ℕ, adj x y = adj y x) → (∀ x : ℕ, adj x x = false) →
  (∃ col : ℕ → Fin 3, ∀ x y : ℕ, x < n → y < n → adj x y = true → col x ≠ col y) →
  let cyc : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c d =>
    a < n ∧ b < n ∧ c < n ∧ d < n ∧ a ≠ c ∧ b ≠ d ∧ adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true;
  ∃ y : ℕ → ℕ → ℤ, ∀ a b c d : ℕ, cyc a b c d →
    (if a < b then 2 * y a b + 1 else -(2 * y b a + 1)) + (if b < c then 2 * y b c + 1 else -(2 * y c b + 1)) +
    (if c < d then 2 * y c d + 1 else -(2 * y d c + 1)) + (if d < a then 2 * y d a + 1 else -(2 * y a d + 1)) = 0
 := by
  intro n adj hsym hloop hex cyc
  obtain ⟨col, hcol⟩ := hex
  refine ⟨fun x x' => if col x' = col x + 1 then 0 else -1, ?_⟩
  intro a b c d hcyc
  simp only [cyc] at hcyc
  obtain ⟨ha, hb, hc, hd, _, _, h1, h2, h3, h4⟩ := hcyc
  have e1 := hcol a b ha hb h1
  have e2 := hcol b c hb hc h2
  have e3 := hcol c d hc hd h3
  have e4 := hcol d a hd ha h4
  beta_reduce
  generalize col a = p at *
  generalize col b = q at *
  generalize col c = r at *
  generalize col d = s at *
  by_cases hab : a < b <;> by_cases hbc : b < c <;> by_cases hcd : c < d <;> by_cases hda : d < a <;>
    simp only [hab, hbc, hcd, hda, ite_true, ite_false] <;> revert e1 e2 e3 e4 <;> revert p q r s <;> decide

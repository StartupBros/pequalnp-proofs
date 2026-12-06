import Mathlib

namespace PEqualNP.Outside.L_clb_797

theorem key3 : ∀ u v : Fin 3 → Fin 3, Function.Injective u →
    (∀ a b, a ≠ b → v b ≠ u a) → v = u := by decide

theorem third : ∀ p q : Fin 3, ∃ c : Fin 3, c ≠ p ∧ c ≠ q := by decide

theorem main : ∀ (k : ℕ) (f : (Fin (k+1) → Fin 3) → Fin 3),
    (∀ x y : Fin (k+1) → Fin 3, (∀ i, x i ≠ y i) → f x ≠ f y) →
    ∃ (i : Fin (k+1)) (σ : Fin 3 → Fin 3), Function.Injective σ ∧ ∀ x, f x = σ (x i) := by
  intro k
  induction k with
  | zero =>
    intro f hf
    refine ⟨0, fun a => f (fun _ => a), ?_, ?_⟩
    · intro a b hab
      by_contra hne
      exact hf (fun _ => a) (fun _ => b) (fun _ => hne) hab
    · intro x
      have : x = fun _ => x 0 := by
        funext j; rw [Fin.eq_zero j]
      simp only
      rw [← this]
  | succ k ih =>
    intro f hf
    have hP : ∀ (a b : Fin 3) (y y' : Fin (k+1) → Fin 3), a ≠ b → (∀ i, y i ≠ y' i) →
        f (Fin.cons a y) ≠ f (Fin.cons b y') := by
      intro a b y y' hab hy
      apply hf
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hab
      · intro j; simpa using hy j
    have hdecomp : ∀ x : Fin (k+2) → Fin 3, x = Fin.cons (x 0) (Fin.tail x) := by
      intro x; exact (Fin.cons_self_tail x).symm
    by_cases hA : ∃ y : Fin (k+1) → Fin 3, Function.Injective (fun a => f (Fin.cons a y))
    · obtain ⟨y, hy⟩ := hA
      have step : ∀ y' : Fin (k+1) → Fin 3, (∀ i, y i ≠ y' i) →
          (fun a => f (Fin.cons a y')) = (fun a => f (Fin.cons a y)) := by
        intro y' hyy
        apply key3 _ _ hy
        intro a b hab
        exact (hP b a y' y (Ne.symm hab) (fun i => (hyy i).symm))
      refine ⟨0, fun a => f (Fin.cons a y), hy, ?_⟩
      intro x
      have hz : ∀ y' : Fin (k+1) → Fin 3, (fun a => f (Fin.cons a y')) = (fun a => f (Fin.cons a y)) := by
        intro y'
        let z : Fin (k+1) → Fin 3 := fun i => (third (y i) (y' i)).choose
        have hz1 : ∀ i, y i ≠ z i := fun i => ((third (y i) (y' i)).choose_spec.1).symm
        have hz2 : ∀ i, z i ≠ y' i := fun i => (third (y i) (y' i)).choose_spec.2
        have e1 := step z hz1
        have hzinj : Function.Injective (fun a => f (Fin.cons a z)) := by rw [e1]; exact hy
        have e2 : (fun a => f (Fin.cons a y')) = (fun a => f (Fin.cons a z)) :=
          key3 _ _ hzinj (fun a b hab => hP b a y' z (Ne.symm hab) (fun i => (hz2 i).symm))
        rw [e2, e1]
      have := congrFun (hz (Fin.tail x)) (x 0)
      simp only at this ⊢
      conv_lhs => rw [hdecomp x]
      exact this
    · push_neg at hA
      have hB : ∀ y : Fin (k+1) → Fin 3, ∃ c p q : Fin 3, p ≠ q ∧ f (Fin.cons p y) = c ∧ f (Fin.cons q y) = c := by
        intro y
        have := hA y
        simp only [Function.Injective, not_forall] at this
        obtain ⟨p, q, hpq, hne⟩ := this
        exact ⟨_, p, q, hne, rfl, hpq.symm⟩
      choose g p q hpq hp hq using hB
      have hg : ∀ y y' : Fin (k+1) → Fin 3, (∀ i, y i ≠ y' i) → g y ≠ g y' := by
        intro y y' hyy heq
        by_cases h : p y' = p y
        · have h1 : p y' ≠ q y := by rw [h]; exact hpq y
          have := hP (p y') (q y) y' y h1 (fun i => (hyy i).symm)
          rw [hp y', hq y] at this
          exact this heq.symm
        · have := hP (p y') (p y) y' y h (fun i => (hyy i).symm)
          rw [hp y', hp y] at this
          exact this heq.symm
      obtain ⟨i, σ, hσ, hgσ⟩ := ih g hg
      have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ
      have claim : ∀ (a : Fin 3) (y : Fin (k+1) → Fin 3), f (Fin.cons a y) = g y := by
        intro a0 y
        by_contra hne
        obtain ⟨t, ht⟩ := hsurj (f (Fin.cons a0 y))
        have hti : t ≠ y i := by
          intro h
          apply hne
          rw [← ht, h, ← hgσ y]
        let y' : Fin (k+1) → Fin 3 := fun j => if h : j = i then t else (third (y j) (y j)).choose
        have hy1 : ∀ j, y j ≠ y' j := by
          intro j
          by_cases h : j = i
          · subst h; simp only [y', dif_pos rfl]; exact hti.symm
          · simp only [y', dif_neg h]; exact ((third (y j) (y j)).choose_spec.1).symm
        have hgy' : g y' = f (Fin.cons a0 y) := by
          rw [hgσ y', ← ht]
          simp [y']
        by_cases h : p y' = a0
        · have h2 : q y' ≠ a0 := by rw [← h]; exact (hpq y').symm
          have := hP (q y') a0 y' y h2 (fun j => (hy1 j).symm)
          rw [hq y', hgy'] at this
          exact this rfl
        · have := hP (p y') a0 y' y h (fun j => (hy1 j).symm)
          rw [hp y', hgy'] at this
          exact this rfl
      refine ⟨i.succ, σ, hσ, fun x => ?_⟩
      have := claim (x 0) (Fin.tail x)
      conv_lhs => rw [hdecomp x]
      exact this.trans (hgσ _)

end PEqualNP.Outside.L_clb_797

theorem PEqualNP.Outside.L_clb_797 : ∀ k : ℕ,
  Nat.card {f : (Fin k → Fin 3) → Fin 3 //
    ∀ x y : Fin k → Fin 3, (∀ i : Fin k, x i ≠ y i) → f x ≠ f y} = 6 * k := by
  intro k
  cases k with
  | zero =>
    have : IsEmpty {f : (Fin 0 → Fin 3) → Fin 3 //
        ∀ x y : Fin 0 → Fin 3, (∀ i : Fin 0, x i ≠ y i) → f x ≠ f y} :=
      ⟨fun ⟨f, hf⟩ => hf (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) rfl⟩
    simp [Nat.card_of_isEmpty]
  | succ m =>
    let Φ : Fin (m+1) × Equiv.Perm (Fin 3) → {f : (Fin (m+1) → Fin 3) → Fin 3 //
        ∀ x y : Fin (m+1) → Fin 3, (∀ i : Fin (m+1), x i ≠ y i) → f x ≠ f y} :=
      fun r => ⟨fun x => r.2 (x r.1), fun x y hxy h => hxy r.1 (r.2.injective h)⟩
    have hinj : Function.Injective Φ := by
      rintro ⟨i, σ⟩ ⟨j, τ⟩ h
      have hf : ∀ x : Fin (m+1) → Fin 3, σ (x i) = τ (x j) := fun x => congrFun (congrArg Subtype.val h) x
      have hij : i = j := by
        by_contra hij
        have e0 := hf (fun _ => 0)
        have e1 := hf (Function.update (fun _ => (0 : Fin 3)) j 1)
        rw [Function.update_of_ne hij] at e1
        simp only [Function.update_self] at e1
        have : τ 0 = τ 1 := by rw [← e0, ← e1]
        exact absurd (τ.injective this) (by decide)
      subst hij
      have : σ = τ := Equiv.ext fun a => hf (fun _ => a)
      rw [this]
    have hsurj : Function.Surjective Φ := by
      rintro ⟨f, hf⟩
      obtain ⟨i, σ', hσ', h⟩ := PEqualNP.Outside.L_clb_797.main m f hf
      refine ⟨(i, Equiv.ofBijective σ' (Finite.injective_iff_bijective.mp hσ')), Subtype.ext (funext fun x => (h x).symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp [Fintype.card_perm]
    ring

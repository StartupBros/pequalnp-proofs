import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171429_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- getD_append_singleton and getD_big are adapted from L_lib_1465 (pequalnp-proofs, Apache-2.0).

lemma getD_append_singleton {α : Type*} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hnone : ([x] : List α)[i - l.length]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone]; rfl

lemma getD_big {α : Type*} (l : List α) (d : α) (i : Nat) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

lemma getD_map_eval {α : Type*} (L : List (α → Bool)) (x : α) (m : ℕ) (hm : m < L.length) :
    (L.map fun g => g x).getD m false = L[m] x := by
  simp [List.getD_eq_getElem?_getD, hm]

lemma wires_snoc (C : Circuit) (g : Gate) (o : ℕ) (x : List Bool) :
    (⟨C.gates ++ [g], o⟩ : Circuit).wires x =
      C.wires x ++ [g.op.eval (g.inputs.map fun i => (C.wires x).getD i false)] := by
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma wires_length (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  unfold Circuit.wires Circuit.size
  generalize C.gates = gs
  induction gs generalizing x with
  | nil => simp
  | cons g t ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

lemma wires_prefix (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  unfold Circuit.wires
  generalize C.gates = gs
  induction gs generalizing x with
  | nil => rfl
  | cons g t ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simp; omega), getD_append_singleton]
    simp only [hj, ↓reduceIte]

lemma wires_mono (C : Circuit) (hC : Monotone2 C) :
    ∀ x y : List Bool, x.length = y.length → (∀ j, x.getD j false = true → y.getD j false = true) →
      ∀ j, (C.wires x).getD j false = true → (C.wires y).getD j false = true := by
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg; have := (hC g hg).1; simpa using this
  unfold Circuit.wires
  generalize C.gates = gs at hg
  induction gs with
  | nil => intro x y _ h; exact h
  | cons g t ih =>
    intro x y hl h
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hl])
    intro j
    rw [getD_append_singleton, getD_append_singleton, hl]
    split_ifs with h1 h2
    · exact h j
    · rcases hg g (by simp) with hop | hop
      · rw [hop]; simp only [GateOp.eval]; intro hv
        rw [List.all_eq_true] at hv ⊢
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        have := hv (x.getD i false) (List.mem_map.2 ⟨i, hi, rfl⟩)
        simpa using h i (by simpa using this)
      · rw [hop]; simp only [GateOp.eval]; intro hv
        rw [List.any_eq_true] at hv ⊢
        obtain ⟨b, hb, hbt⟩ := hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        exact ⟨y.getD i false, List.mem_map.2 ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hbt)⟩
    · exact id

section has
variable {α : Type*} (L : List (α → Bool)) (A : α → Prop)

def Has (C : Circuit) (f : α → Bool) : Prop :=
  ∃ j < L.length + C.size, ∀ x, A x → (C.wires (L.map fun g => g x)).getD j false = f x

def Good (C : Circuit) : Prop := Monotone2 C ∧ ReadsBack L.length C

lemma good_nil : Good L ⟨[], 0⟩ :=
  ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩

lemma has_input (C : Circuit) (g : α → Bool) (hg : g ∈ L) : Has L A C g := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  refine ⟨k, by omega, fun x _ => ?_⟩
  rw [wires_prefix _ _ _ (by simpa using hk), getD_map_eval L x k hk]

lemma has_gate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (C : Circuit) (hC : Good L C)
    (f1 f2 : α → Bool) (h1 : Has L A C f1) (h2 : Has L A C f2) :
    ∃ C', Good L C' ∧ (∀ f, Has L A C f → Has L A C' f) ∧
      Has L A C' (fun x => op.eval [f1 x, f2 x]) := by
  obtain ⟨j1, hj1, e1⟩ := h1
  obtain ⟨j2, hj2, e2⟩ := h2
  refine ⟨⟨C.gates ++ [⟨op, [j1, j2]⟩], C.output⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hC.1 g hg
    · refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    unfold gateAt at hi
    simp only at hi
    rw [getD_append_singleton] at hi
    split_ifs at hi with h3 h4
    · exact hC.2 j h3 i hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      unfold Circuit.size at hj1 hj2
      rcases hi with rfl | rfl <;> omega
    · omega
  · rintro f ⟨j, hj, e⟩
    refine ⟨j, ?_, fun x hx => ?_⟩
    · simp only [Circuit.size, List.length_append, List.length_singleton]
      unfold Circuit.size at hj; omega
    · have hj' : j < (C.wires (L.map fun g => g x)).length := by rw [wires_length]; simpa using hj
      rw [wires_snoc C _ C.output, getD_append_singleton]
      simp only [hj', ↓reduceIte]
      exact e x hx
  · refine ⟨L.length + C.size, by simp [Circuit.size], fun x hx => ?_⟩
    have hl : (C.wires (L.map fun g => g x)).length = L.length + C.size := by rw [wires_length]; simp
    rw [wires_snoc C _ C.output, getD_append_singleton, hl]
    simp only [lt_irrefl, ↓reduceIte, List.map_cons, List.map_nil]
    rw [e1 x hx, e2 x hx]

lemma has_and (T : Finset (α → Bool)) (hT : ∀ g ∈ T, g ∈ L) (htrue : (fun _ => true) ∈ L) :
    ∀ C, Good L C → ∃ C', Good L C' ∧ (∀ f, Has L A C f → Has L A C' f) ∧
      ∃ f, (∀ x, f x = true ↔ ∀ g ∈ T, g x = true) ∧ Has L A C' f := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro C hC
    exact ⟨C, hC, fun f h => h, fun _ => true, by simp, has_input L A C _ htrue⟩
  | @insert g T hg ih =>
    intro C hC
    obtain ⟨C1, hC1, hm1, f1, hf1, hT1⟩ :=
      ih (fun g' hg' => hT g' (Finset.mem_insert_of_mem hg')) C hC
    obtain ⟨C2, hC2, hm2, h2⟩ := has_gate L A GateOp.and (Or.inl rfl) C1 hC1 _ _ hT1
      (has_input L A C1 g (hT g (Finset.mem_insert_self g T)))
    refine ⟨C2, hC2, fun f h => hm2 f (hm1 f h), _, ?_, h2⟩
    intro x
    simp [GateOp.eval, hf1, Finset.forall_mem_insert, and_comm]

lemma has_or {ι : Type*} (S : Finset ι) (T : ι → Finset (α → Bool)) (hT : ∀ s ∈ S, ∀ g ∈ T s, g ∈ L)
    (htrue : (fun _ => true) ∈ L) (hfalse : (fun _ => false) ∈ L) :
    ∀ C, Good L C → ∃ C', Good L C' ∧ (∀ f, Has L A C f → Has L A C' f) ∧
      ∃ f, (∀ x, f x = true ↔ ∃ s ∈ S, ∀ g ∈ T s, g x = true) ∧ Has L A C' f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro C hC
    exact ⟨C, hC, fun f h => h, fun _ => false, by simp, has_input L A C _ hfalse⟩
  | @insert s S hs ih =>
    intro C hC
    obtain ⟨C1, hC1, hm1, f1, hf1, h1⟩ :=
      ih (fun s' hs' => hT s' (Finset.mem_insert_of_mem hs')) C hC
    obtain ⟨C2, hC2, hm2, f2, hf2, h2⟩ :=
      has_and L A (T s) (hT s (Finset.mem_insert_self s S)) htrue C1 hC1
    obtain ⟨C3, hC3, hm3, h3⟩ := has_gate L A GateOp.or (Or.inr rfl) C2 hC2 _ _ (hm2 _ h1) h2
    refine ⟨C3, hC3, fun f h => hm3 f (hm2 f (hm1 f h)), _, ?_, h3⟩
    intro x
    simp only [GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true, hf1, hf2,
      Finset.exists_mem_insert]
    exact or_comm

end has
section cube
variable {n : ℕ}

def fbit (i : Fin n) (x : Finset (Fin n)) : Bool := decide (i ∈ x)
def fneg (i : Fin n) (x : Finset (Fin n)) : Bool := !(fbit i x)
def fraw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image fbit
def fflip (i : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if i ∈ x then x.erase i else insert i x
def fmargin (v : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ x ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x), min (v x) (v (fflip i x))
def fprotects (i : Fin n) (k : Nat) (w : Finset (Fin n) → Nat) : Prop :=
    ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < k → ∀ (S : Finset (Fin n)) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (fraw ∪ S.image fneg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : Finset (Fin n), lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = fneg target x) ↔
        S = Finset.univ)

lemma fflip_of_not_mem (i : Fin n) (x : Finset (Fin n)) (h : i ∉ x) : fflip i x = insert i x := by
  simp [fflip, h]

lemma sum_split (i : Fin n) (g : Finset (Fin n) → ℕ) :
    ∑ x, g x = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), (g x + g (insert i x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => i ∉ x)]
  congr 1
  symm
  apply Finset.sum_nbij' (fun x => insert i x) (fun y => y.erase i)
  · intro x hx; simp
  · intro y hy; simp
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.erase_insert hx
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
    exact Finset.insert_erase hy
  · intro x hx; rfl

lemma fmargin_eq (v : Finset (Fin n) → ℕ) (i : Fin n) :
    fmargin v i = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), min (v x) (v (insert i x)) := by
  unfold fmargin
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [fflip_of_not_mem i x hx]

lemma fraw_true : (fun _ => true : Finset (Fin n) → Bool) ∈ (fraw : Finset (Finset (Fin n) → Bool)) := by
  simp [fraw]

lemma fraw_false : (fun _ => false : Finset (Fin n) → Bool) ∈ (fraw : Finset (Finset (Fin n) → Bool)) := by
  simp [fraw]

lemma survivor_edge (i : Fin n) (k : ℕ) (v lost : Finset (Fin n) → ℕ) (hk : k ≤ fmargin v i)
    (hl : ∑ x, lost x < k) :
    ∃ x, i ∉ x ∧ lost x < v x ∧ lost (insert i x) < v (insert i x) := by
  by_contra H
  push Not at H
  have h1 : fmargin v i ≤ ∑ x, lost x := by
    rw [fmargin_eq, sum_split i lost]
    refine Finset.sum_le_sum (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases lt_or_ge (lost x) (v x) with h | h
    · have := H x hx h; have := min_le_right (v x) (v (insert i x)); omega
    · have := min_le_left (v x) (v (insert i x)); omega
  omega

lemma protects_iff (i : Fin n) (k : ℕ) (v : Finset (Fin n) → ℕ) :
    fprotects i k v ↔ k ≤ fmargin v i := by
  constructor
  · intro hp
    by_contra hk
    push Not at hk
    let lost : Finset (Fin n) → ℕ := fun x => if i ∉ x then (if v x ≤ v (insert i x) then v x else 0)
        else (if v (x.erase i) ≤ v x then 0 else v x)
    have hsum : ∑ x, lost x = fmargin v i := by
      rw [fmargin_eq, sum_split i lost]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [lost, Finset.mem_insert_self, not_true_eq_false, hx, not_false_eq_true, ↓reduceIte,
        Finset.erase_insert hx]
      split_ifs with h <;> omega
    have hkill : ∀ x, i ∉ x → lost x < v x → ¬ lost (insert i x) < v (insert i x) := by
      intro x hx h1 h2
      simp only [lost, hx, not_false_eq_true, ↓reduceIte] at h1
      simp only [lost, Finset.mem_insert_self, not_true_eq_false, ↓reduceIte, Finset.erase_insert hx] at h2
      split_ifs at h1 h2 <;> omega
    let S : Finset (Fin n) := Finset.univ.erase i
    let L := (fraw ∪ S.image fneg).toList
    let A : Finset (Fin n) → Prop := fun x => lost x < v x
    have htrue : (fun _ => true) ∈ L := by
      simp only [L, Finset.mem_toList, Finset.mem_union]; exact Or.inl fraw_true
    have hfalse : (fun _ => false) ∈ L := by
      simp only [L, Finset.mem_toList, Finset.mem_union]; exact Or.inl fraw_false
    let S0 := Finset.univ.filter (fun x0 : Finset (Fin n) => lost x0 < v x0 ∧ i ∉ x0)
    let T : Finset (Fin n) → Finset (Finset (Fin n) → Bool) := fun x0 =>
      x0.image fbit ∪ ((Finset.univ.erase i) \ x0).image fneg
    have hT : ∀ s ∈ S0, ∀ g ∈ T s, g ∈ L := by
      intro s _ g hg
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hg
      simp only [L, Finset.mem_toList, Finset.mem_union, Finset.mem_image]
      rcases hg with ⟨j, _, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩
      · left; simp [fraw]
      · right; exact ⟨j, hj, rfl⟩
    obtain ⟨C, hC, -, f, hf, hfC⟩ := has_or L A S0 T hT htrue hfalse ⟨[], 0⟩ (good_nil L)
    have hfneg : ∀ x, A x → f x = fneg i x := by
      intro x hx
      by_cases hix : i ∈ x
      · have : fneg i x = false := by simp [fneg, fbit, hix]
        rw [this, Bool.eq_false_iff]
        intro hfx
        obtain ⟨s, hs, hall⟩ := (hf x).1 hfx
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hxs : x = insert i s := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hix]
          · simp only [Finset.mem_insert, hji, false_or]
            constructor
            · intro hjx; by_contra hjs
              have := hall (fneg j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [hji, hjs])))
              simp [fneg, fbit, hjx] at this
            · intro hjs
              have := hall (fbit j) (by simp [T]; exact Or.inl ⟨j, hjs, rfl⟩)
              simpa [fbit] using this
        subst hxs
        exact hkill s hs.2 hs.1 hx
      · have : fneg i x = true := by simp [fneg, fbit, hix]
        rw [this]
        refine (hf x).2 ⟨x, by simp [S0]; exact ⟨hx, hix⟩, fun g hg => ?_⟩
        simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hg
        rcases hg with ⟨j, hj, rfl⟩ | ⟨j, ⟨_, hj⟩, rfl⟩
        · simp [fbit, hj]
        · simp [fneg, fbit, hj]
    have hmain := hp lost (by omega) S C.size (subset_refl _)
    simp only at hmain
    have hSne : S ≠ Finset.univ := by
      intro h; have : i ∈ S := by rw [h]; exact Finset.mem_univ i
      simp [S] at this
    apply hSne
    refine hmain.1 ⟨⟨C.gates, 0⟩, hC.1, hC.2, ?_, le_refl _, ?_⟩
    · show 0 < L.length + C.size
      have := List.length_pos_of_mem htrue; omega
    · intro target
      by_cases ht : target = i
      · subst ht
        obtain ⟨j, hj, e⟩ := hfC
        exact ⟨j, hj, fun x hx => (e x hx).trans (hfneg x hx)⟩
      · have hin : fneg target ∈ L := by
          simp only [L, Finset.mem_toList, Finset.mem_union, Finset.mem_image]
          right; exact ⟨target, by simp [S, ht], rfl⟩
        exact has_input L A C _ hin
  · intro hk lost hl S p hS
    simp only
    constructor
    · rintro ⟨C, hmono, -, -, -, htgt⟩
      by_contra hSu
      have hiS : i ∉ S := by
        intro hi; apply hSu
        ext j; simp only [Finset.mem_univ, iff_true]
        by_cases hj : j = i
        · rw [hj]; exact hi
        · exact hS (by simp [hj])
      obtain ⟨x0, hx0, hs0, hs1⟩ := survivor_edge i k v lost hk hl
      obtain ⟨j, -, e⟩ := htgt i
      have e0 := e x0 hs0
      have e1 := e (insert i x0) hs1
      have h0 : fneg i x0 = true := by simp [fneg, fbit, hx0]
      have h1 : fneg i (insert i x0) = false := by simp [fneg, fbit]
      rw [h0] at e0
      rw [h1] at e1
      set L := (fraw ∪ S.image fneg).toList
      have := wires_mono C hmono (L.map fun g => g x0) (L.map fun g => g (insert i x0)) (by simp)
        (fun m hm => ?_) j e0
      · rw [e1] at this; exact Bool.false_ne_true this
      · by_cases hmL : m < L.length
        · rw [getD_map_eval L _ m hmL] at hm ⊢
          have hmem : L[m] ∈ fraw ∪ S.image fneg := Finset.mem_toList.1 (List.getElem_mem hmL)
          generalize L[m] = g at hm hmem ⊢
          simp only [fraw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ((rfl | rfl) | ⟨j', rfl⟩) | ⟨j', hj', rfl⟩
          · exact hm
          · rfl
          · simp only [fbit, decide_eq_true_eq] at hm ⊢; exact Finset.mem_insert_of_mem hm
          · have hji : j' ≠ i := fun h => hiS (h ▸ hj')
            simp only [fneg, fbit, Bool.not_eq_true', decide_eq_false_iff_not] at hm ⊢
            simp [hji, hm]
        · rw [getD_big _ _ _ (by simp; omega)] at hm; exact absurd hm Bool.false_ne_true
    · rintro rfl
      set L := (fraw ∪ (Finset.univ : Finset (Fin n)).image fneg).toList
      have htrue : (fun _ => true) ∈ L := by
        simp only [L, Finset.mem_toList, Finset.mem_union]; exact Or.inl fraw_true
      refine ⟨⟨[], 0⟩, (good_nil L).1, (good_nil L).2, ?_, by simp [Circuit.size], fun target => ?_⟩
      · show 0 < L.length + 0
        have := List.length_pos_of_mem htrue; omega
      · have hin : fneg target ∈ L := by
          simp only [L, Finset.mem_toList, Finset.mem_union, Finset.mem_image]
          right; exact ⟨target, Finset.mem_univ _, rfl⟩
        exact has_input L (fun x => lost x < v x) ⟨[], 0⟩ _ hin

end cube
section fold
variable {n : ℕ}

/-! Folded-cube definitions for 171429 (standard instances; they unfold by `rfl` to the row's lets). -/

def fU (a : Fin n) : Finset (Fin n) := Finset.univ.erase a
def fV (a : Fin n) : Finset (Finset (Fin n)) := ((Finset.univ : Finset (Fin n)).erase a).powerset
def frep (a : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if a ∈ x then Finset.univ \ x else x
def fstep (a : Fin n) (z : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := frep a (fflip i z)
def fsplit (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (decide (frep a x ∈ P)) (decide (a ∈ x))
def fw (t : ℕ) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ :=
  if x = z ∨ x = Finset.univ \ z then t else t/2 + (if f x then 1 else 0)
def fQ (n : ℕ) : ℕ := 2^(n-2)
def freadBit (a : Fin n) (t : ℕ) (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) (i : Fin n) : Bool :=
  decide ((t * fQ n - fmargin (fw t z (fsplit a P)) i) % 2 = 1)
/-- `fD i z`: `(z.erase i).card` is even. For odd `n` it cuts exactly the folded edges not in direction `i`;
for even `n`, `fD a` cuts every folded edge. -/
def fD (i : Fin n) (z : Finset (Fin n)) : Bool := decide ((z.erase i).card % 2 = 0)
/-- The vertices `{d < k} \ {a}` of the odd cycle (`k = 0..n`). -/
def fv (a : Fin n) (k : ℕ) : Finset (Fin n) := (Finset.univ.filter (fun d : Fin n => d.val < k)).erase a
/-- Cell `k` of the odd cycle translated by `x`. -/
def fcyc (a : Fin n) (x : Finset (Fin n)) (k : Fin n) : Finset (Fin n) × Fin n :=
  if k = a then (symmDiff (fU a) x, k) else (symmDiff (fv a k.val) x, k)

end fold
section cubefacts
variable {n : ℕ}

lemma mem_fV {a : Fin n} {z : Finset (Fin n)} : z ∈ fV a ↔ a ∉ z := by
  simp only [fV, Finset.mem_powerset]
  constructor
  · intro h ha
    have := h ha
    simp at this
  · intro h x hx
    rw [Finset.mem_erase]
    exact ⟨fun hxa => h (hxa ▸ hx), Finset.mem_univ x⟩

lemma card_fV (a : Fin n) : (fV a).card = 2^(n-1) := by
  rw [fV, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]

lemma fQ_even (hn : 3 ≤ n) : fQ n % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  show 2^(k+3-2) % 2 = 0
  rw [show k + 3 - 2 = k + 1 by omega, pow_succ, Nat.mul_mod_left]

lemma a1_frep_mem (a : Fin n) (x : Finset (Fin n)) : frep a x ∈ fV a := by
  rw [mem_fV]
  unfold frep
  split_ifs with h
  · simp [h]
  · exact h

lemma fstep_mem (a : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a) (i : Fin n) : fstep a z i ∈ fV a := by
  exact a1_frep_mem a _

lemma a1_fflip_fflip (i : Fin n) (z : Finset (Fin n)) : fflip i (fflip i z) = z := by
  unfold fflip
  by_cases h : i ∈ z
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

lemma a1_fflip_ne (i : Fin n) (z : Finset (Fin n)) : fflip i z ≠ z := by
  intro heq
  unfold fflip at heq
  split_ifs at heq with hi
  · have : i ∈ z.erase i := by rw [heq]; exact hi
    simp at this
  · exact hi (by rw [← heq]; exact Finset.mem_insert_self i z)

lemma a1_not_mem_fflip (a i : Fin n) (z : Finset (Fin n)) (hz : a ∉ z) (h : i ≠ a) : a ∉ fflip i z := by
  unfold fflip
  split_ifs
  · exact fun hh => hz (Finset.mem_of_mem_erase hh)
  · rw [Finset.mem_insert]
    rintro (hh | hh)
    · exact h hh.symm
    · exact hz hh

lemma a1_fstep_of_ne (a j : Fin n) (z : Finset (Fin n)) (hz : a ∉ z) (h : j ≠ a) :
    fstep a z j = fflip j z := by
  have := a1_not_mem_fflip a j z hz h
  simp only [fstep, frep, this, ↓reduceIte]

lemma a1_fstep_self (a : Fin n) (z : Finset (Fin n)) (hz : a ∉ z) :
    fstep a z a = Finset.univ \ insert a z := by
  simp only [fstep, frep, fflip, hz, ↓reduceIte, Finset.mem_insert_self]

lemma fstep_fstep (a : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a) (i : Fin n) :
    fstep a (fstep a z i) i = z := by
  rw [mem_fV] at hz
  by_cases h : i = a
  · rw [h, a1_fstep_self a z hz, a1_fstep_self a _ (by simp)]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
    by_cases hx : x = a
    · rw [hx]; simp [hz]
    · simp [hx]
  · rw [a1_fstep_of_ne a i z hz h, a1_fstep_of_ne a i _ (a1_not_mem_fflip a i z hz h) h,
      a1_fflip_fflip]

lemma fstep_ne (hn : 2 ≤ n) (a : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a) (i : Fin n) :
    fstep a z i ≠ z := by
  rw [mem_fV] at hz
  by_cases h : i = a
  · rw [h, a1_fstep_self a z hz]
    obtain ⟨b, hb⟩ : ∃ b : Fin n, b ≠ a := by
      rcases Nat.eq_zero_or_pos a.val with h0 | h0
      · refine ⟨⟨1, by omega⟩, fun hh => ?_⟩
        have := congrArg Fin.val hh
        simp only at this
        omega
      · refine ⟨⟨0, by omega⟩, fun hh => ?_⟩
        have := congrArg Fin.val hh
        simp only at this
        omega
    intro heq
    rw [Finset.ext_iff] at heq
    have := heq b
    simp [hb] at this
  · rw [a1_fstep_of_ne a i z hz h]
    exact a1_fflip_ne i z

/-- A fixed-point-free involution of `fV a` that flips `χ` halves it. -/
lemma halfcount (hn : 3 ≤ n) (a : Fin n) (χ : Finset (Fin n) → Bool) (τ : Finset (Fin n) → Finset (Fin n))
    (hτV : ∀ z ∈ fV a, τ z ∈ fV a) (hττ : ∀ z ∈ fV a, τ (τ z) = z) (hχ : ∀ z ∈ fV a, χ (τ z) ≠ χ z) :
    ((fV a).filter (fun z => χ z = true)).card = fQ n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := fV a) (fun z => χ z = true)
  have hbij : ((fV a).filter (fun z => χ z = true)).card =
      ((fV a).filter (fun z => ¬ χ z = true)).card := by
    apply Finset.card_nbij' τ τ
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨hτV z hz.1, ?_⟩
      have := hχ z hz.1
      rw [hz.2] at this
      simpa using this
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨hτV z hz.1, ?_⟩
      have := hχ z hz.1
      simp only [Bool.not_eq_true] at hz
      rw [hz.2] at this
      simpa using this
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter] at hz
      exact hττ z hz.1
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter] at hz
      exact hττ z hz.1
  rw [card_fV] at hsplit
  have hpow : 2^(n-1) = 2 * 2^(n-2) := by
    rw [← pow_succ']
    congr 1
    omega
  show _ = 2^(n-2)
  omega

lemma a1_fD_ne_iff (i : Fin n) (s t : Finset (Fin n)) :
    fD i s ≠ fD i t ↔ ((s.erase i).card + (t.erase i).card) % 2 = 1 := by
  unfold fD
  rw [ne_eq, decide_eq_decide]
  omega

lemma a1_card_fflip (j : Fin n) (s : Finset (Fin n)) :
    (j ∈ s ∧ (fflip j s).card + 1 = s.card) ∨ (j ∉ s ∧ (fflip j s).card = s.card + 1) := by
  unfold fflip
  by_cases h : j ∈ s
  · left
    simp only [h, ↓reduceIte, true_and]
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨j, h⟩
    omega
  · right
    simp only [h, ↓reduceIte, not_false_eq_true, true_and]
    exact Finset.card_insert_of_notMem h

lemma a1_erase_fflip (i j : Fin n) (s : Finset (Fin n)) (h : j ≠ i) :
    (fflip j s).erase i = fflip j (s.erase i) := by
  unfold fflip
  by_cases hj : j ∈ s
  · have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨h, hj⟩
    simp only [hj, hj', ↓reduceIte]
    exact Finset.erase_right_comm
  · have hj' : j ∉ s.erase i := fun hh => hj (Finset.mem_of_mem_erase hh)
    simp only [hj, hj', ↓reduceIte]
    exact Finset.erase_insert_of_ne h

lemma a1_erase_fflip_self (i : Fin n) (s : Finset (Fin n)) : (fflip i s).erase i = s.erase i := by
  unfold fflip
  split_ifs with h
  · exact Finset.erase_idem
  · rw [Finset.erase_insert h, Finset.erase_eq_of_notMem h]

lemma fD_cut (hn : 3 ≤ n) (a i j : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a) :
    fD i (fstep a z j) ≠ fD i z ↔ (if j = a then (if i = a then n % 2 = 0 else n % 2 = 1) else j ≠ i) := by
  rw [mem_fV] at hz
  rw [a1_fD_ne_iff]
  have h1 : (Finset.univ \ insert a z).card = n - (insert a z).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 : (insert a z).card = z.card + 1 := Finset.card_insert_of_notMem hz
  have h3 : (insert a z).card ≤ n := by
    simpa using Finset.card_le_univ (insert a z)
  split_ifs with hja hia
  · rw [hja, hia, a1_fstep_self a z hz, Finset.erase_eq_of_notMem (by simp),
      Finset.erase_eq_of_notMem hz]
    omega
  · rw [hja, a1_fstep_self a z hz, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
    have hiff : i ∈ Finset.univ \ insert a z ↔ i ∉ z := by simp [hia]
    by_cases hi : i ∈ z
    · have hi' : i ∉ Finset.univ \ insert a z := by rw [hiff]; exact not_not.mpr hi
      have := Finset.card_pos.mpr ⟨i, hi⟩
      simp only [hi, hi', ↓reduceIte]
      omega
    · have hi' : i ∈ Finset.univ \ insert a z := hiff.mpr hi
      have := Finset.card_pos.mpr ⟨i, hi'⟩
      simp only [hi, hi', ↓reduceIte]
      omega
  · rw [a1_fstep_of_ne a j z hz hja]
    by_cases hji : j = i
    · rw [hji, a1_erase_fflip_self]
      simp only [ne_eq, not_true_eq_false, iff_false]
      omega
    · rw [a1_erase_fflip i j z hji]
      simp only [ne_eq, hji, not_false_eq_true, iff_true]
      rcases a1_card_fflip j (z.erase i) with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega

lemma card_fD (hn : 3 ≤ n) (a i : Fin n) : ((fV a).filter (fun z => fD i z = true)).card = fQ n := by
  obtain ⟨c, hca, hci⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ i := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon ⟨0, by omega⟩
    have h1 := hcon ⟨1, by omega⟩
    have h2 := hcon ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  apply halfcount hn a (fD i) (fflip c)
  · intro z hz
    rw [mem_fV] at hz ⊢
    exact a1_not_mem_fflip a c z hz hca
  · intro z _
    exact a1_fflip_fflip c z
  · intro z hz
    have h := (fD_cut hn a i c z hz).mpr (by simp only [hca, ↓reduceIte]; exact hci)
    rwa [a1_fstep_of_ne a c z (mem_fV.mp hz) hca] at h

end cubefacts
section oddcycle
variable {n : ℕ}

/-! Local helpers for the odd-cycle block (A1's `mem_fV` etc. are proved elsewhere; these carry `a2_` names). -/

lemma a2_mem_fV {a : Fin n} {z : Finset (Fin n)} : z ∈ fV a ↔ a ∉ z := by
  simp only [fV, Finset.mem_powerset]
  constructor
  · intro h ha
    exact (Finset.mem_erase.1 (h ha)).1 rfl
  · intro h y hy
    exact Finset.mem_erase.2 ⟨fun e => h (e ▸ hy), Finset.mem_univ y⟩

lemma a2_mem_fv (a : Fin n) (k : ℕ) (m : Fin n) : m ∈ fv a k ↔ m.val < k ∧ m ≠ a := by
  simp only [fv, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

lemma a2_mem_fU (a : Fin n) (m : Fin n) : m ∈ fU a ↔ m ≠ a := by
  simp [fU]

lemma a2_w0 (a : Fin n) (x : Finset (Fin n)) : symmDiff (fv a 0) x = x := by
  ext m
  simp [Finset.mem_symmDiff, a2_mem_fv]

lemma a2_fv_top (a : Fin n) : fv a n = fU a := by
  ext m
  simp [a2_mem_fv, a2_mem_fU, m.isLt]

lemma a2_fv_succ_self (a : Fin n) : fv a (a.val + 1) = fv a a.val := by
  ext m
  simp only [a2_mem_fv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : m.val ≠ a.val := fun e => h2 (Fin.ext e)
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma a2_not_mem_symmDiff (a : Fin n) (s x : Finset (Fin n)) (hs : a ∉ s) (hx : a ∉ x) :
    a ∉ symmDiff s x := by
  rw [Finset.mem_symmDiff]
  tauto

lemma a2_frep_of_not_mem (a : Fin n) (z : Finset (Fin n)) (h : a ∉ z) : frep a z = z := by
  simp [frep, h]

/-- One step of the cycle: from `{d < k} \ {a} ∆ x` in direction `k ≠ a` to `{d < k+1} \ {a} ∆ x`. -/
lemma a2_step (a : Fin n) (x : Finset (Fin n)) (hx : a ∉ x) (k : ℕ) (hk : k < n) (hka : k ≠ a.val) :
    fstep a (symmDiff (fv a k) x) ⟨k, hk⟩ = symmDiff (fv a (k+1)) x := by
  have hflip : fflip ⟨k, hk⟩ (symmDiff (fv a k) x) = symmDiff (fv a (k+1)) x := by
    ext m
    by_cases hm : m = ⟨k, hk⟩
    · subst hm
      have hna : (⟨k, hk⟩ : Fin n) ≠ a := fun e => hka (by rw [← e])
      by_cases h1 : (⟨k, hk⟩ : Fin n) ∈ x
      · simp [fflip, Finset.mem_symmDiff, a2_mem_fv, h1, hna]
      · simp [fflip, Finset.mem_symmDiff, a2_mem_fv, h1, hna]
    · have hmk : m.val ≠ k := fun e => hm (Fin.ext e)
      have e1 : m ∈ fv a (k+1) ↔ m ∈ fv a k := by
        simp only [a2_mem_fv]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      unfold fflip
      split_ifs
      · rw [Finset.mem_erase, Finset.mem_symmDiff, Finset.mem_symmDiff, e1]
        simp [hm]
      · rw [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_symmDiff, e1]
        simp [hm]
  unfold fstep
  rw [hflip]
  exact a2_frep_of_not_mem a _ (a2_not_mem_symmDiff a _ x (by simp [a2_mem_fv]) hx)

/-- The closing step of the cycle: direction `a` from `(univ.erase a) ∆ x` returns to `x`. -/
lemma a2_last (a : Fin n) (x : Finset (Fin n)) (hx : a ∉ x) : fstep a (symmDiff (fU a) x) a = x := by
  have hn : a ∉ symmDiff (fU a) x := a2_not_mem_symmDiff a _ x (by simp [fU]) hx
  unfold fstep frep
  rw [fflip_of_not_mem a _ hn]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  ext m
  by_cases hm : m = a
  · subst hm; simp [hx]
  · simp [Finset.mem_symmDiff, fU, hm]

lemma fcyc_snd (a : Fin n) (x : Finset (Fin n)) (k : Fin n) : (fcyc a x k).2 = k := by
  unfold fcyc
  split_ifs <;> rfl

lemma fcyc_mem (a : Fin n) (x : Finset (Fin n)) (hx : x ∈ fV a) (k : Fin n) : (fcyc a x k).1 ∈ fV a := by
  have hax : a ∉ x := a2_mem_fV.1 hx
  apply a2_mem_fV.2
  unfold fcyc
  split_ifs
  · exact a2_not_mem_symmDiff a _ x (by simp [fU]) hax
  · exact a2_not_mem_symmDiff a _ x (by simp [a2_mem_fv]) hax

lemma fcyc_inj (a : Fin n) (x x' : Finset (Fin n)) (k k' : Fin n) (h : fcyc a x k = fcyc a x' k') :
    x = x' ∧ k = k' := by
  have h2 : k = k' := by
    have := congrArg Prod.snd h
    rwa [fcyc_snd, fcyc_snd] at this
  subst h2
  refine ⟨?_, rfl⟩
  have h1 := congrArg Prod.fst h
  unfold fcyc at h1
  split_ifs at h1
  · exact symmDiff_right_inj.1 h1
  · exact symmDiff_right_inj.1 h1

/-- For odd `n` the cells of one translate form an odd cycle, so every labelling leaves one of them uncut. -/
lemma fcyc_uncut (hn : 3 ≤ n) (hodd : n % 2 = 1) (a : Fin n) (x : Finset (Fin n)) (hx : x ∈ fV a)
    (χ : Finset (Fin n) → Bool) :
    ∃ k : Fin n, χ (fcyc a x k).1 = χ (fstep a (fcyc a x k).1 (fcyc a x k).2) := by
  have hax : a ∉ x := a2_mem_fV.1 hx
  by_contra H
  have H' : ∀ k : Fin n, χ (fcyc a x k).1 ≠ χ (fstep a (fcyc a x k).1 (fcyc a x k).2) :=
    fun k e => H ⟨k, e⟩
  have hcut : ∀ k (hk : k < n), k ≠ a.val →
      χ (symmDiff (fv a (k+1)) x) ≠ χ (symmDiff (fv a k) x) := by
    intro k hk hka
    have hna : (⟨k, hk⟩ : Fin n) ≠ a := fun e => hka (by rw [← e])
    have := H' ⟨k, hk⟩
    simp only [fcyc, hna, ↓reduceIte] at this
    rw [a2_step a x hax k hk hka] at this
    exact fun e => this e.symm
  have hcutA : χ (symmDiff (fv a n) x) ≠ χ (symmDiff (fv a 0) x) := by
    have := H' a
    simp only [fcyc, ↓reduceIte] at this
    rw [a2_last a x hax] at this
    rw [a2_fv_top, a2_w0]
    exact this
  have hind : ∀ k, k ≤ n → (χ (symmDiff (fv a k) x) = χ (symmDiff (fv a 0) x) ↔
      (k - (if a.val < k then 1 else 0)) % 2 = 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      by_cases hka : k = a.val
      · have hw : symmDiff (fv a (k+1)) x = symmDiff (fv a k) x := by
          rw [hka, a2_fv_succ_self]
        rw [hw, ih']
        have h1 : a.val < k + 1 := by omega
        have h2 : ¬ a.val < k := by omega
        simp only [h1, h2, ↓reduceIte]
        omega
      · have hc := hcut k (by omega) hka
        have hP : (k + 1 - (if a.val < k + 1 then 1 else 0)) = (k - (if a.val < k then 1 else 0)) + 1 := by
          split_ifs <;> omega
        rw [hP]
        have hb : χ (symmDiff (fv a (k+1)) x) = χ (symmDiff (fv a 0) x) ↔
            ¬ (χ (symmDiff (fv a k) x) = χ (symmDiff (fv a 0) x)) := by
          revert hc
          generalize χ (symmDiff (fv a (k+1)) x) = b1
          generalize χ (symmDiff (fv a k) x) = b2
          generalize χ (symmDiff (fv a 0) x) = b3
          cases b1 <;> cases b2 <;> cases b3 <;> decide
        rw [hb, ih']
        generalize (k - if a.val < k then 1 else 0) = P
        omega
  have han : a.val < n := a.isLt
  have := (hind n le_rfl).2 (by simp only [han, ↓reduceIte]; omega)
  exact hcutA this

end oddcycle
section readbit
variable {n : ℕ}

/-! Helpers for `readBit_eq` (all prefixed `b_`). Notation in the comments: `f = fsplit a P`,
`w = fw t z f`, `I = {x | i ∉ x}`, `J = {x ∈ I | c ∉ x}` for a fixed `c ∉ {i, a}`,
`σ x = (insert i x)ᶜ` (an involution of `I` swapping `J` and `I \ J`). -/

lemma b_mem_fV {a : Fin n} {z : Finset (Fin n)} : z ∈ fV a ↔ a ∉ z := by
  simp only [fV, Finset.mem_powerset]
  constructor
  · intro h ha
    have := h ha
    simp at this
  · intro h x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    exact h hx

lemma b_exists_c (hn : 3 ≤ n) (i a : Fin n) : ∃ c : Fin n, c ≠ i ∧ c ≠ a := by
  have h : 0 < ((Finset.univ.erase i).erase a).card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := a)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
  exact ⟨c, hc.2, hc.1⟩

lemma b_card2 (j k : Fin n) (hjk : j ≠ k) :
    ((Finset.univ.filter (fun y : Finset (Fin n) => j ∉ y)).filter (fun y => k ∉ y)).card =
      2 ^ (n - 2) := by
  have e : (Finset.univ.filter (fun y : Finset (Fin n) => j ∉ y)).filter (fun y => k ∉ y) =
      ((Finset.univ.erase j).erase k).powerset := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨hj, hk⟩ x hx
      exact ⟨fun h => hk (h ▸ hx), fun h => hj (h ▸ hx)⟩
    · intro h
      exact ⟨fun hj => (h hj).2 rfl, fun hk => (h hk).1 rfl⟩
  rw [e, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  congr 1

lemma b_pow_even (hn : 3 ≤ n) : 2 ^ (n - 2) % 2 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n - 2 = k + 1 := ⟨n - 3, by omega⟩
  rw [hk, pow_succ]
  omega

lemma b_frep (a : Fin n) (x : Finset (Fin n)) : frep a x = if a ∈ x then xᶜ else x := by
  simp only [frep, Finset.compl_eq_univ_sdiff]

lemma b_frep_compl (a : Fin n) (x : Finset (Fin n)) : frep a xᶜ = frep a x := by
  rw [b_frep, b_frep]
  by_cases h : a ∈ x <;> simp [h]

/-- Step 1 of the paper proof: `f (univ \ x) = !f x`. -/
lemma b_fsplit_compl (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    fsplit a P xᶜ = !fsplit a P x := by
  unfold fsplit
  rw [b_frep_compl]
  by_cases h : a ∈ x <;> by_cases h2 : frep a x ∈ P <;> simp [h, h2]

lemma b_fw (t : ℕ) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) :
    fw t z f x = if x = z ∨ x = zᶜ then t else t / 2 + (if f x then 1 else 0) := by
  simp only [fw, Finset.compl_eq_univ_sdiff]

lemma b_compl_sp (z x : Finset (Fin n)) : (xᶜ = z ∨ xᶜ = zᶜ) ↔ (x = z ∨ x = zᶜ) := by
  constructor
  · rintro (h | h)
    · right; rw [← h, compl_compl]
    · left; exact compl_injective h
  · rintro (h | h)
    · right; rw [h]
    · left; rw [h, compl_compl]

lemma b_fw_compl (t : ℕ) (a : Fin n) (P : Finset (Finset (Fin n))) (z x : Finset (Fin n)) :
    fw t z (fsplit a P) xᶜ =
      if x = z ∨ x = zᶜ then t else t / 2 + (if fsplit a P x then 0 else 1) := by
  rw [b_fw, b_fsplit_compl]
  by_cases h : x = z ∨ x = zᶜ
  · have h' := (b_compl_sp z x).mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬(xᶜ = z ∨ xᶜ = zᶜ) := fun hh => h ((b_compl_sp z x).mp hh)
    simp only [h, h', ↓reduceIte]
    cases fsplit a P x <;> rfl

lemma b_ins_sig {i : Fin n} {x : Finset (Fin n)} (hx : i ∉ x) : insert i (insert i x)ᶜ = xᶜ := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [hj]

lemma b_ins_compl_ins (i : Fin n) (z : Finset (Fin n)) : insert i (insert i z)ᶜ = (z.erase i)ᶜ := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma b_ins_erase (i : Fin n) (z : Finset (Fin n)) : insert i (z.erase i) = insert i z := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- `x` and `insert i x` are never both in `{z, zᶜ}`. -/
lemma b_not_both {c i : Fin n} (hci : c ≠ i) {x : Finset (Fin n)} (hx : i ∉ x) (z : Finset (Fin n)) :
    ¬((x = z ∨ x = zᶜ) ∧ (insert i x = z ∨ insert i x = zᶜ)) := by
  have h1 : insert i x ≠ x := fun h => hx (Finset.insert_eq_self.mp h)
  have h2 : insert i x ≠ xᶜ := by
    intro h
    have h3 : c ∈ insert i x ↔ c ∈ xᶜ := by rw [h]
    simp [hci] at h3
  rintro ⟨hA | hA, hB | hB⟩
  · exact h1 (hB.trans hA.symm)
  · apply h2; rw [hB, hA]
  · apply h2; rw [hB, hA, compl_compl]
  · exact h1 (hB.trans hA.symm)

/-- Step 4 arithmetic: a pair `x, σ x` contributes `t - [non-special cut]`. -/
lemma b_arith (t : ℕ) (ht : t % 2 = 1) (A B : Prop) [Decidable A] [Decidable B] (α β : Bool)
    (hAB : ¬(A ∧ B)) :
    min (if A then t else t / 2 + (if α then 1 else 0)) (if B then t else t / 2 + (if β then 1 else 0)) +
      min (if B then t else t / 2 + (if β then 0 else 1)) (if A then t else t / 2 + (if α then 0 else 1)) +
      (if A ∨ B then 0 else if α = β then 0 else 1) = t := by
  by_cases hA : A <;> by_cases hB : B
  · exact absurd ⟨hA, hB⟩ hAB
  all_goals cases α <;> cases β <;> simp [hA, hB] <;> omega

lemma b_pair (t : ℕ) (ht : t % 2 = 1) (a c i : Fin n) (hci : c ≠ i) (P : Finset (Finset (Fin n)))
    (z x : Finset (Fin n)) (hx : i ∉ x) :
    min (fw t z (fsplit a P) x) (fw t z (fsplit a P) (insert i x)) +
      min (fw t z (fsplit a P) (insert i x)ᶜ) (fw t z (fsplit a P) xᶜ) +
      (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then 0
        else if fsplit a P x = fsplit a P (insert i x) then 0 else 1) = t := by
  rw [b_fw_compl, b_fw_compl, b_fw, b_fw]
  exact b_arith t ht _ _ _ _ (b_not_both hci hx z)

lemma b_pair_J (t : ℕ) (ht : t % 2 = 1) (a c i : Fin n) (hci : c ≠ i) (P : Finset (Finset (Fin n)))
    (z x : Finset (Fin n))
    (hx : x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x)) :
    min (fw t z (fsplit a P) x) (fw t z (fsplit a P) (insert i x)) +
      min (fw t z (fsplit a P) (insert i x)ᶜ) (fw t z (fsplit a P) (insert i (insert i x)ᶜ)) +
      (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then 0
        else if fsplit a P x = fsplit a P (insert i x) then 0 else 1) = t := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [b_ins_sig hx.1]
  exact b_pair t ht a c i hci P z x hx.1

/-- Step 3: split `I` by `c ∉ x` and reindex the `c ∈ x` half by `σ`. -/
lemma b_sum_I (c i : Fin n) (hci : c ≠ i) (g : Finset (Fin n) → ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), g x =
    ∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
      (g x + g (insert i x)ᶜ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x))
    (fun x => c ∉ x) g, Finset.sum_add_distrib]
  congr 1
  symm
  apply Finset.sum_nbij' (fun x => (insert i x)ᶜ) (fun x => (insert i x)ᶜ)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp [hx.2, hci]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp [not_not.mp hx.2]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [b_ins_sig hx.1, compl_compl]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [b_ins_sig hx.1, compl_compl]
  · intro x _; rfl

/-- `fmargin w i + N = t * Q`, where `N` counts the non-special cut pairs in `J`. -/
lemma b_margin (t : ℕ) (ht : t % 2 = 1) (a c i : Fin n) (hci : c ≠ i) (P : Finset (Finset (Fin n)))
    (z : Finset (Fin n)) :
    fmargin (fw t z (fsplit a P)) i +
      ∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
        (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then 0
          else if fsplit a P x = fsplit a P (insert i x) then 0 else 1) = t * fQ n := by
  rw [fmargin_eq, b_sum_I c i hci
      (fun x => min (fw t z (fsplit a P) x) (fw t z (fsplit a P) (insert i x))),
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (b_pair_J t ht a c i hci P z),
    Finset.sum_const, smul_eq_mul, b_card2 i c hci.symm, fQ, mul_comm]

lemma b_cut_E (s : Finset (Finset (Fin n))) (a i : Fin n) (P : Finset (Finset (Fin n)))
    (z : Finset (Fin n)) :
    ∑ x ∈ s, (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then 0
          else if fsplit a P x = fsplit a P (insert i x) then 0 else 1) +
      ∑ x ∈ s, (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then
          (if fsplit a P x = fsplit a P (insert i x) then 0 else 1) else 0) =
    ∑ x ∈ s, (if fsplit a P x = fsplit a P (insert i x) then 0 else 1) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> omega

/-- The special pair: exactly one element of `J` meets `{z, zᶜ}` (it is
`if c ∈ z then (insert i z)ᶜ else z.erase i`), and its cut is the cut of the `z`-edge. -/
lemma b_E_sum {c i : Fin n} (hci : c ≠ i) (a : Fin n) (P : Finset (Finset (Fin n)))
    (z : Finset (Fin n)) :
    ∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
      (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then
        (if fsplit a P x = fsplit a P (insert i x) then 0 else 1) else 0) =
    (if fsplit a P (z.erase i) = fsplit a P (insert i z) then 0 else 1) := by
  have hmem : (if c ∈ z then (insert i z)ᶜ else z.erase i) ∈
      (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x) := by
    by_cases hc : c ∈ z
    · simp [hc]
    · simp [hc]
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · by_cases hc : c ∈ z
    · simp only [hc, ↓reduceIte]
      have hsp : ((insert i z)ᶜ = z ∨ (insert i z)ᶜ = zᶜ) ∨
          (insert i (insert i z)ᶜ = z ∨ insert i (insert i z)ᶜ = zᶜ) := by
        by_cases hi : i ∈ z
        · left; right; rw [Finset.insert_eq_of_mem hi]
        · right; right; exact b_ins_sig hi
      simp only [hsp, ↓reduceIte]
      rw [b_ins_compl_ins, b_fsplit_compl, b_fsplit_compl]
      generalize fsplit a P (insert i z) = β
      generalize fsplit a P (z.erase i) = α
      cases α <;> cases β <;> rfl
    · simp only [hc, ↓reduceIte]
      have hsp : (z.erase i = z ∨ z.erase i = zᶜ) ∨
          (insert i (z.erase i) = z ∨ insert i (z.erase i) = zᶜ) := by
        by_cases hi : i ∈ z
        · right; left; exact Finset.insert_erase hi
        · left; left; exact Finset.erase_eq_of_notMem hi
      simp only [hsp, ↓reduceIte]
      rw [b_ins_erase]
  · intro b hb hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hns : ¬((b = z ∨ b = zᶜ) ∨ (insert i b = z ∨ insert i b = zᶜ)) := by
      intro hsp
      apply hne
      rcases hsp with (h | h) | (h | h)
      · rw [← h]
        simp only [hb.2, ↓reduceIte, Finset.erase_eq_of_notMem hb.1]
      · have hz : z = bᶜ := by rw [h, compl_compl]
        rw [hz]
        have h1 : c ∈ bᶜ := Finset.mem_compl.mpr hb.2
        have h2 : insert i bᶜ = bᶜ := Finset.insert_eq_of_mem (Finset.mem_compl.mpr hb.1)
        simp only [h1, ↓reduceIte, h2, compl_compl]
      · rw [← h]
        have h1 : c ∉ insert i b := by simp [hci, hb.2]
        simp only [h1, ↓reduceIte, Finset.erase_insert hb.1]
      · have hz : z = (insert i b)ᶜ := by rw [h, compl_compl]
        rw [hz]
        have h1 : c ∈ (insert i b)ᶜ := by simp [hci, hb.2]
        simp only [h1, ↓reduceIte, b_ins_sig hb.1, compl_compl]
    simp only [hns, ↓reduceIte]

lemma b_D_K (s : Finset (Finset (Fin n))) (a i : Fin n) (P : Finset (Finset (Fin n))) :
    ∑ x ∈ s, (if fsplit a P x = fsplit a P (insert i x) then 0 else 1) +
      2 * ∑ x ∈ s, (if (fsplit a P x && fsplit a P (insert i x)) = true then 1 else 0) =
    ∑ x ∈ s, ((if fsplit a P x then 1 else 0) + (if fsplit a P (insert i x) then 1 else 0)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  generalize fsplit a P x = α
  generalize fsplit a P (insert i x) = β
  cases α <;> cases β <;> rfl

/-- `x ↦ {x, insert i x}` partitions `{y | c ∉ y}` when `x` runs over `J`. -/
lemma b_sumJ (c i : Fin n) (hci : c ≠ i) (g : Finset (Fin n) → ℕ) :
    ∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
      (g x + g (insert i x)) =
    ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y), g y := by
  rw [Finset.sum_filter, Finset.sum_filter (fun y => c ∉ y) g, sum_split i]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hc : c ∈ x
  · have h1 : c ∈ insert i x := Finset.mem_insert_of_mem hc
    simp only [hc, h1, not_true_eq_false, ↓reduceIte, add_zero]
  · have h1 : c ∉ insert i x := by simp [hci, hc]
    simp only [hc, h1, not_false_eq_true, ↓reduceIte]

lemma b_DK_J (a c i : Fin n) (hci : c ≠ i) (P : Finset (Finset (Fin n))) :
    ∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
        (if fsplit a P x = fsplit a P (insert i x) then 0 else 1) +
      2 * ∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
        (if (fsplit a P x && fsplit a P (insert i x)) = true then 1 else 0) =
    ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y), (if fsplit a P y then 1 else 0) := by
  rw [b_D_K]
  exact b_sumJ c i hci (fun y => if fsplit a P y then 1 else 0)

lemma b_f_par (s : Finset (Finset (Fin n))) (a : Fin n) (P : Finset (Finset (Fin n))) :
    ∑ y ∈ s, (if fsplit a P y then 1 else 0) +
      2 * ∑ y ∈ s, (if frep a y ∈ P ∧ a ∈ y then 1 else 0) =
    ∑ y ∈ s, (if frep a y ∈ P then 1 else 0) + ∑ y ∈ s, (if a ∈ y then 1 else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  unfold fsplit
  by_cases h1 : frep a y ∈ P <;> by_cases h2 : a ∈ y <;> simp [h1, h2]

/-- `frep a` maps `{y | c ∉ y}` bijectively onto `fV a`. -/
lemma b_sum_frep (a c : Fin n) (P : Finset (Finset (Fin n))) (hP : P ⊆ fV a) :
    ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y), (if frep a y ∈ P then 1 else 0) =
      P.card := by
  have e : ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y),
      (if frep a y ∈ P then 1 else 0) = ∑ y ∈ fV a, (if y ∈ P then 1 else 0) := by
    apply Finset.sum_nbij' (frep a) (fun y => if c ∈ y then yᶜ else y)
    · intro y _
      rw [b_mem_fV, b_frep]
      by_cases h : a ∈ y
      · simp [h]
      · simp [h]
    · intro y hy
      rw [b_mem_fV] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : c ∈ y
      · simp [h]
      · simp [h]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [b_frep]
      by_cases h : a ∈ y
      · have h2 : c ∈ yᶜ := Finset.mem_compl.mpr hy
        simp [h, h2]
      · simp [h, hy]
    · intro y hy
      rw [b_mem_fV] at hy
      by_cases h : c ∈ y
      · have h2 : a ∈ yᶜ := Finset.mem_compl.mpr hy
        simp only [h, ↓reduceIte]
        rw [b_frep]
        simp [h2]
      · simp only [h, ↓reduceIte]
        rw [b_frep]
        simp [hy]
    · intro y _; rfl
  rw [e, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP]

lemma b_sum_a (a c : Fin n) (hca : c ≠ a) :
    ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y), (if a ∈ y then 1 else 0) =
      2 ^ (n - 2) := by
  rw [Finset.sum_filter, sum_split a, ← b_card2 a c hca.symm, Finset.card_filter]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  by_cases hc : c ∈ x
  · have h1 : c ∈ insert a x := Finset.mem_insert_of_mem hc
    simp [hc, h1]
  · have h1 : c ∉ insert a x := by simp [hca, hc]
    simp [hc, h1, hx]

lemma b_G_par (a c : Fin n) (hca : c ≠ a) (P : Finset (Finset (Fin n))) (hP : P ⊆ fV a) :
    ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y), (if fsplit a P y then 1 else 0) +
      2 * ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => c ∉ y),
        (if frep a y ∈ P ∧ a ∈ y then 1 else 0) =
    P.card + 2 ^ (n - 2) := by
  rw [b_f_par, b_sum_frep a c P hP, b_sum_a a c hca]

/-- The cut of the `z`-edge: `[f z ≠ f (fflip i z)] = [z ∈ P] + [fstep a z i ∈ P] + [i = a] (mod 2)`. -/
lemma b_DZ_par (a i : Fin n) (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) (hz : a ∉ z) :
    ((if fsplit a P (z.erase i) = fsplit a P (insert i z) then 0 else 1) + (if i = a then 1 else 0) +
      (if z ∈ P then 1 else 0) + (if fstep a z i ∈ P then 1 else 0)) % 2 = 0 := by
  have e1 : fsplit a P z = decide (z ∈ P) := by
    unfold fsplit
    rw [b_frep]
    simp [hz]
  by_cases hiz : i ∈ z
  · have hia : i ≠ a := fun h => hz (h ▸ hiz)
    have e2 : fsplit a P (z.erase i) = decide (fstep a z i ∈ P) := by
      have hf : fflip i z = z.erase i := by simp [fflip, hiz]
      have ha : a ∉ z.erase i := fun h => hz (Finset.mem_of_mem_erase h)
      unfold fsplit fstep
      rw [hf, b_frep]
      simp [ha]
    rw [Finset.insert_eq_of_mem hiz, e1, e2]
    by_cases h1 : z ∈ P <;> by_cases h2 : fstep a z i ∈ P <;> simp [h1, h2, hia]
  · have e2 : fsplit a P (insert i z) = xor (decide (fstep a z i ∈ P)) (decide (i = a)) := by
      have hf : fflip i z = insert i z := by simp [fflip, hiz]
      have ha : (a ∈ insert i z) ↔ i = a := by
        rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact h.symm
          · exact absurd h hz
        · intro h
          exact Or.inl h.symm
      unfold fsplit fstep
      rw [hf]
      simp only [ha]
    rw [Finset.erase_eq_of_notMem hiz, e1, e2]
    by_cases h3 : i = a
    · subst h3
      by_cases h1 : z ∈ P <;> by_cases h2 : fstep i z i ∈ P <;> simp [h1, h2]
    · by_cases h1 : z ∈ P <;> by_cases h2 : fstep a z i ∈ P <;> simp [h1, h2, h3]

lemma b_par_arith (N Es Ds K Gs K' p q DZ r u v : ℕ) (e1 : N + Es = Ds) (e2 : Es = DZ)
    (e3 : Ds + 2 * K = Gs) (e4 : Gs + 2 * K' = p + q) (e5 : (DZ + r + u + v) % 2 = 0)
    (e6 : q % 2 = 0) : N % 2 = (p + r + u + v) % 2 := by
  omega

lemma b_N_parity (hn : 3 ≤ n) (a c i : Fin n) (hci : c ≠ i) (hca : c ≠ a)
    (P : Finset (Finset (Fin n))) (hP : P ⊆ fV a) (z : Finset (Fin n)) (hz : z ∈ fV a) :
    (∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)).filter (fun x => c ∉ x),
        (if (x = z ∨ x = zᶜ) ∨ (insert i x = z ∨ insert i x = zᶜ) then 0
          else if fsplit a P x = fsplit a P (insert i x) then 0 else 1)) % 2 =
      (P.card + (if i = a then 1 else 0) + (if z ∈ P then 1 else 0) +
        (if fstep a z i ∈ P then 1 else 0)) % 2 :=
  b_par_arith _ _ _ _ _ _ _ _ _ _ _ _
    (b_cut_E _ a i P z) (b_E_sum hci a P z) (b_DK_J a c i hci P) (b_G_par a c hca P hP)
    (b_DZ_par a i P z (b_mem_fV.mp hz)) (b_pow_even hn)

lemma b_final (M N T R : ℕ) (h1 : M + N = T) (h2 : N % 2 = R % 2) :
    decide ((T - M) % 2 = 1) = decide (R % 2 = 1) := by
  have h3 : T - M = N := by omega
  rw [h3, h2]

/-- The parity identity behind 171429: for `P ⊆ fV a`, `z ∈ fV a` and odd `t`,
`readBit P z i = |P| + [i = a] + [z ∈ P] + [step z i ∈ P] (mod 2)`. -/
lemma readBit_eq (hn : 3 ≤ n) (a : Fin n) (t : ℕ) (ht : t % 2 = 1) (P : Finset (Finset (Fin n)))
    (hP : P ⊆ fV a) (z : Finset (Fin n)) (hz : z ∈ fV a) (i : Fin n) :
    freadBit a t P z i = decide ((P.card + (if i = a then 1 else 0) + (if z ∈ P then 1 else 0) +
      (if fstep a z i ∈ P then 1 else 0)) % 2 = 1) := by
  obtain ⟨c, hci, hca⟩ := b_exists_c hn i a
  unfold freadBit
  exact b_final _ _ _ _ (b_margin t ht a c i hci P z) (b_N_parity hn a c i hci hca P hP z hz)

end readbit
section good
variable {n : ℕ}

/-- `B` meets the uncut set of every odd `D ⊆ fV a` in at least `r` cells. A cell `(z, i)` is uncut by `D`
when both ends `z` and `fstep a z i` of its folded edge lie on the same side of `D`. -/
def fgood (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (r : ℕ) : Prop :=
  ∀ D ⊆ fV a, D.card % 2 = 1 → r ≤ (B.filter (fun e => (e.1 ∈ D ↔ fstep a e.1 e.2 ∈ D))).card

/-- The row's `recovers`, with an abstract `rb` in place of its `readBit`. -/
def frecovers (a : Fin n) (rb : Finset (Finset (Fin n)) → Finset (Fin n) → Fin n → Bool)
    (B : Finset (Finset (Fin n) × Fin n)) (u b : ℕ) : Prop :=
  ∀ E ⊆ B, E.card ≤ u → ∀ report : Finset (Fin n) → Fin n → Bool, ∀ P ⊆ fV a, ∀ R ⊆ fV a,
    ((B \ E).filter (fun e => report e.1 e.2 ≠ rb P e.1 e.2)).card ≤ b →
    ((B \ E).filter (fun e => report e.1 e.2 ≠ rb R e.1 e.2)).card ≤ b → P.card % 2 = R.card % 2

/-- The half `fD i = true` of the folded cube. -/
def fDset (a i : Fin n) : Finset (Finset (Fin n)) := (fV a).filter (fun z => fD i z = true)

/-- The direction-`j` cells on side `s` of `χ`. -/
def fmatch (a : Fin n) (χ : Finset (Fin n) → Bool) (j : Fin n) (s : Bool) : Finset (Finset (Fin n) × Fin n) :=
  ((fV a).filter (fun z => χ z = s)) ×ˢ {j}

/-- The `n` cells of the odd cycle translated by `x`. -/
def fcycle (a : Fin n) (x : Finset (Fin n)) : Finset (Finset (Fin n) × Fin n) :=
  Finset.univ.image (fcyc a x)

end good
section recov
variable {n : ℕ}

/-- Parity core of the key fact: two parity bits over sums of different parity differ exactly when the
two membership xors agree. -/
lemma c_par (p r x : ℕ) (zp zr fp fr : Prop) [Decidable zp] [Decidable zr] [Decidable fp] [Decidable fr]
    (h : p % 2 ≠ r % 2) :
    (decide ((p + x + (if zp then 1 else 0) + (if fp then 1 else 0)) % 2 = 1) ≠
      decide ((r + x + (if zr then 1 else 0) + (if fr then 1 else 0)) % 2 = 1)) ↔
      ((zp ∧ ¬zr ∨ zr ∧ ¬zp) ↔ (fp ∧ ¬fr ∨ fr ∧ ¬fp)) := by
  by_cases hzp : zp <;> by_cases hzr : zr <;> by_cases hfp : fp <;> by_cases hfr : fr <;>
    simp [hzp, hzr, hfp, hfr] <;> omega

/-- Key fact: for `P`, `R` of different parity, `rb P` and `rb R` differ exactly on the cells left uncut
by `P ∆ R`. -/
lemma c_key (a : Fin n) (rb : Finset (Finset (Fin n)) → Finset (Fin n) → Fin n → Bool)
    (hrb : ∀ P ⊆ fV a, ∀ z ∈ fV a, ∀ i : Fin n, rb P z i = decide ((P.card + (if i = a then 1 else 0) +
      (if z ∈ P then 1 else 0) + (if fstep a z i ∈ P then 1 else 0)) % 2 = 1))
    (P : Finset (Finset (Fin n))) (hP : P ⊆ fV a) (R : Finset (Finset (Fin n))) (hR : R ⊆ fV a)
    (hpar : P.card % 2 ≠ R.card % 2) (z : Finset (Fin n)) (hz : z ∈ fV a) (i : Fin n) :
    rb P z i ≠ rb R z i ↔ (z ∈ symmDiff P R ↔ fstep a z i ∈ symmDiff P R) := by
  rw [hrb P hP z hz i, hrb R hR z hz i, Finset.mem_symmDiff, Finset.mem_symmDiff]
  exact c_par _ _ _ _ _ _ _ hpar

/-- Sets of different parity have an odd symmetric difference. -/
lemma c_odd {α : Type*} [DecidableEq α] (P R : Finset α) (h : P.card % 2 ≠ R.card % 2) :
    (symmDiff P R).card % 2 = 1 := by
  rw [symmDiff_eq_sup_sdiff_inf, Finset.card_sdiff_of_subset Finset.inter_subset_union]
  have h1 := Finset.card_union_add_card_inter P R
  have h2 := Finset.card_le_card (Finset.inter_subset_union (s := P) (t := R))
  omega

/-- Recovery is the same as meeting every odd uncut set `u + 2b + 1` times, once `rb` obeys the parity identity. -/
lemma frecovers_iff (a : Fin n) (rb : Finset (Finset (Fin n)) → Finset (Fin n) → Fin n → Bool)
    (hrb : ∀ P ⊆ fV a, ∀ z ∈ fV a, ∀ i : Fin n, rb P z i = decide ((P.card + (if i = a then 1 else 0) +
      (if z ∈ P then 1 else 0) + (if fstep a z i ∈ P then 1 else 0)) % 2 = 1))
    (B : Finset (Finset (Fin n) × Fin n)) (hB : ∀ e ∈ B, e.1 ∈ fV a) (u b : ℕ) :
    frecovers a rb B u b ↔ fgood a B (u + 2 * b + 1) := by
  constructor
  · intro H D hD hodd
    by_contra hlt
    rw [not_le] at hlt
    set Ch := B.filter (fun e => (e.1 ∈ D ↔ fstep a e.1 e.2 ∈ D)) with hCh
    obtain ⟨E, hECh, hEc⟩ := Finset.exists_subset_card_eq (min_le_right u Ch.card)
    obtain ⟨H1, hH1, hH1c⟩ := Finset.exists_subset_card_eq (min_le_right b (Ch \ E).card)
    have hCE : (Ch \ E).card = Ch.card - E.card := Finset.card_sdiff_of_subset hECh
    have hEB : E ⊆ B := hECh.trans (Finset.filter_subset _ _)
    let report : Finset (Fin n) → Fin n → Bool := fun z i => if (z, i) ∈ H1 then rb ∅ z i else rb D z i
    have hD0 : D.card % 2 ≠ (∅ : Finset (Finset (Fin n))).card % 2 := by simp [hodd]
    have key : ∀ e ∈ B, (rb D e.1 e.2 ≠ rb ∅ e.1 e.2 ↔ (e.1 ∈ D ↔ fstep a e.1 e.2 ∈ D)) := by
      intro e he
      have := c_key a rb hrb D hD ∅ (Finset.empty_subset _) hD0 e.1 (hB e he) e.2
      simpa [Finset.mem_symmDiff] using this
    have h1 : ((B \ E).filter (fun e => report e.1 e.2 ≠ rb D e.1 e.2)).card ≤ b := by
      calc _ ≤ H1.card := by
            apply Finset.card_le_card
            intro e he
            simp only [Finset.mem_filter, report, Prod.mk.eta] at he
            by_contra hn
            simp [hn] at he
        _ ≤ b := by omega
    have h2 : ((B \ E).filter (fun e => report e.1 e.2 ≠ rb ∅ e.1 e.2)).card ≤ b := by
      calc _ ≤ ((Ch \ E) \ H1).card := by
            apply Finset.card_le_card
            intro e he
            simp only [Finset.mem_filter, Finset.mem_sdiff, report, Prod.mk.eta] at he
            obtain ⟨⟨heB, heE⟩, hne⟩ := he
            have hH : e ∉ H1 := by
              intro hH
              simp [hH] at hne
            simp only [hH, ↓reduceIte] at hne
            have hu := (key e heB).mp hne
            simp only [Finset.mem_sdiff, hCh, Finset.mem_filter]
            exact ⟨⟨⟨heB, hu⟩, heE⟩, hH⟩
        _ ≤ b := by
            rw [Finset.card_sdiff_of_subset hH1]
            omega
    have := H E hEB (by omega) report D hD ∅ (Finset.empty_subset _) h1 h2
    simp [hodd] at this
  · intro G E hE hEu report P hP R hR h1 h2
    by_contra hne
    have hDsub : symmDiff P R ⊆ fV a := Finset.symmDiff_subset_union.trans (Finset.union_subset hP hR)
    have hG := G _ hDsub (c_odd P R hne)
    have hsub : B.filter (fun e => (e.1 ∈ symmDiff P R ↔ fstep a e.1 e.2 ∈ symmDiff P R)) ⊆
        E ∪ (((B \ E).filter (fun e => report e.1 e.2 ≠ rb P e.1 e.2)) ∪
          ((B \ E).filter (fun e => report e.1 e.2 ≠ rb R e.1 e.2))) := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heB, hu⟩ := he
      by_cases heE : e ∈ E
      · exact Finset.mem_union_left _ heE
      · have hPR := (c_key a rb hrb P hP R hR hne e.1 (hB e heB) e.2).mpr hu
        apply Finset.mem_union_right
        by_cases hr : report e.1 e.2 = rb P e.1 e.2
        · apply Finset.mem_union_right
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨heB, heE⟩, fun h => hPR (hr.symm.trans h)⟩
        · apply Finset.mem_union_left
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨heB, heE⟩, hr⟩
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le E (((B \ E).filter (fun e => report e.1 e.2 ≠ rb P e.1 e.2)) ∪
          ((B \ E).filter (fun e => report e.1 e.2 ≠ rb R e.1 e.2)))
    have c3 := Finset.card_union_le ((B \ E).filter (fun e => report e.1 e.2 ≠ rb P e.1 e.2))
          ((B \ E).filter (fun e => report e.1 e.2 ≠ rb R e.1 e.2))
    omega

end recov
section goodfacts
variable {n : ℕ}

lemma d0_bool_ne (u v s : Bool) (h : u ≠ v) : ¬ (u = s ↔ v = s) := by
  revert h; cases u <;> cases v <;> cases s <;> decide

lemma d0_bool_other (u v s : Bool) (h : u ≠ v) (hv : ¬ v = s) : u = s := by
  revert h hv; cases u <;> cases v <;> cases s <;> decide

lemma uncut_sd_far (D : Finset (Finset (Fin n))) (y z z' : Finset (Fin n)) (hz : z ≠ y) (hz' : z' ≠ y) :
    ((z ∈ symmDiff D {y} ↔ z' ∈ symmDiff D {y}) ↔ (z ∈ D ↔ z' ∈ D)) := by
  by_cases h1 : z ∈ D <;> by_cases h2 : z' ∈ D <;> simp [Finset.mem_symmDiff, h1, h2, hz, hz']

lemma uncut_sd_near (D : Finset (Finset (Fin n))) (y z z' : Finset (Fin n)) (hzz : z ≠ z')
    (hy : z = y ∨ z' = y) : ((z ∈ symmDiff D {y} ↔ z' ∈ symmDiff D {y}) ↔ ¬ (z ∈ D ↔ z' ∈ D)) := by
  have hzz' : z' ≠ z := fun h => hzz h.symm
  rcases hy with rfl | rfl
  · by_cases h1 : z ∈ D <;> by_cases h2 : z' ∈ D <;> simp [Finset.mem_symmDiff, h1, h2, hzz']
  · by_cases h1 : z ∈ D <;> by_cases h2 : z' ∈ D <;> simp [Finset.mem_symmDiff, h1, h2, hzz]

lemma sd_single_sub (a : Fin n) (D : Finset (Finset (Fin n))) (hD : D ⊆ fV a) (y : Finset (Fin n))
    (hy : y ∈ fV a) : symmDiff D {y} ⊆ fV a := by
  intro x hx
  rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
  rcases hx with ⟨h, _⟩ | ⟨rfl, _⟩
  · exact hD h
  · exact hy

lemma sd_single_card (D : Finset (Finset (Fin n))) (y : Finset (Fin n)) (h : D.card % 2 = 0) :
    (symmDiff D {y}).card % 2 = 1 := by
  by_cases hy : y ∈ D
  · have heq : symmDiff D {y} = D.erase y := by
      ext x
      by_cases hx : x = y
      · subst hx; simp [Finset.mem_symmDiff, hy]
      · simp [Finset.mem_symmDiff, hx]
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨y, hy⟩
    rw [heq, Finset.card_erase_of_mem hy]
    omega
  · have heq : symmDiff D {y} = insert y D := by
      ext x
      by_cases hx : x = y
      · subst hx; simp [Finset.mem_symmDiff, hy]
      · simp [Finset.mem_symmDiff, hx]
    rw [heq, Finset.card_insert_of_notMem hy]
    omega

lemma odd_has_uncut (hn : 3 ≤ n) (a : Fin n) (D : Finset (Finset (Fin n))) (hD : D ⊆ fV a)
    (hodd : D.card % 2 = 1) (j : Fin n) : ∃ z ∈ fV a, (z ∈ D ↔ fstep a z j ∈ D) := by
  by_contra hcon
  have hcon' : ∀ z ∈ fV a, ¬ (z ∈ D ↔ fstep a z j ∈ D) := fun z hz h => hcon ⟨z, hz, h⟩
  have h : ((fV a).filter (fun z => decide (z ∈ D) = true)).card = fQ n :=
    halfcount hn a (fun z => decide (z ∈ D)) (fun z => fstep a z j)
      (fun z hz => fstep_mem a z hz j) (fun z hz => fstep_fstep a z hz j)
      (fun z hz => by
        simp only [ne_eq, decide_eq_decide]
        exact fun h' => hcon' z hz h'.symm)
  have hfilt : (fV a).filter (fun z => decide (z ∈ D) = true) = D := by
    ext z
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hD h, h⟩⟩
  rw [hfilt] at h
  have := fQ_even hn
  omega

/-- If `D0` (even) cuts every cell of a good `B`, every vertex `y` is touched by at least `r` cells of `B`. -/
lemma good_star (hn : 3 ≤ n) (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (hB : ∀ e ∈ B, e.1 ∈ fV a)
    (r : ℕ) (hg : fgood a B r) (D0 : Finset (Finset (Fin n))) (hD0 : D0 ⊆ fV a) (heven : D0.card % 2 = 0)
    (hcut : ∀ e ∈ B, ¬ (e.1 ∈ D0 ↔ fstep a e.1 e.2 ∈ D0)) (y : Finset (Fin n)) (hy : y ∈ fV a) :
    r ≤ (B.filter (fun e => e.1 = y ∨ fstep a e.1 e.2 = y)).card := by
  have hD : symmDiff D0 {y} ⊆ fV a := sd_single_sub a D0 hD0 y hy
  have hodd : (symmDiff D0 {y}).card % 2 = 1 := sd_single_card D0 y heven
  refine le_trans (hg _ hD hodd) (Finset.card_le_card ?_)
  intro e he
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  by_contra hfar
  have h1 : e.1 ≠ y := fun h => hfar (Or.inl h)
  have h2 : fstep a e.1 e.2 ≠ y := fun h => hfar (Or.inr h)
  exact hcut e he.1 ((uncut_sd_far D0 y _ _ h1 h2).mp he.2)

/-- If no cell of a good `B` touches `y`, every even `D0` leaves at least `r` cells of `B` uncut. -/
lemma good_avoid (hn : 3 ≤ n) (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (hB : ∀ e ∈ B, e.1 ∈ fV a)
    (r : ℕ) (hg : fgood a B r) (D0 : Finset (Finset (Fin n))) (hD0 : D0 ⊆ fV a) (heven : D0.card % 2 = 0)
    (y : Finset (Fin n)) (hy : y ∈ fV a) (hfar : ∀ e ∈ B, e.1 ≠ y ∧ fstep a e.1 e.2 ≠ y) :
    r ≤ (B.filter (fun e => (e.1 ∈ D0 ↔ fstep a e.1 e.2 ∈ D0))).card := by
  have hD : symmDiff D0 {y} ⊆ fV a := sd_single_sub a D0 hD0 y hy
  have hodd : (symmDiff D0 {y}).card % 2 = 1 := sd_single_card D0 y heven
  refine le_trans (hg _ hD hodd) (Finset.card_le_card ?_)
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, (uncut_sd_far D0 y _ _ (hfar e he.1).1 (hfar e he.1).2).mp he.2⟩

/-- A cell cut by `D0` touches at most one vertex of `D0`. -/
lemma star_disjoint (a : Fin n) (D0 : Finset (Finset (Fin n))) (e : Finset (Fin n) × Fin n)
    (hcut : ¬ (e.1 ∈ D0 ↔ fstep a e.1 e.2 ∈ D0)) (y y' : Finset (Fin n)) (hy : y ∈ D0) (hy' : y' ∈ D0)
    (h1 : e.1 = y ∨ fstep a e.1 e.2 = y) (h2 : e.1 = y' ∨ fstep a e.1 e.2 = y') : y = y' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h1.symm.trans h2
  · exact absurd (iff_of_true (by rw [h1]; exact hy) (by rw [h2]; exact hy')) hcut
  · exact absurd (iff_of_true (by rw [h2]; exact hy') (by rw [h1]; exact hy)) hcut
  · exact h1.symm.trans h2

lemma price_ge_of_choice {ι : Type*} (I : Finset ι) (B : Finset (Finset (Fin n) × Fin n)) (p : Fin n → ℕ)
    (c : ι → Finset (Fin n) × Fin n) (hc : ∀ i ∈ I, c i ∈ B) (hinj : ∀ i ∈ I, ∀ j ∈ I, c i = c j → i = j) :
    ∑ i ∈ I, p (c i).2 ≤ ∑ e ∈ B, p e.2 := by
  have hinj' : Set.InjOn c ↑I := by
    intro i hi j hj h
    exact hinj i hi j hj h
  calc ∑ i ∈ I, p (c i).2 = ∑ e ∈ I.image c, p e.2 := (Finset.sum_image (f := fun e => p e.2) hinj').symm
    _ ≤ ∑ e ∈ B, p e.2 := by
      apply Finset.sum_le_sum_of_subset
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨i, hi, rfl⟩ := he
      exact hc i hi

lemma fDset_sub (a i : Fin n) : fDset a i ⊆ fV a := by
  unfold fDset
  exact Finset.filter_subset _ _

lemma fDset_card (hn : 3 ≤ n) (a i : Fin n) : (fDset a i).card = fQ n := by
  unfold fDset
  exact card_fD hn a i

lemma fDset_uncut (hn : 3 ≤ n) (a i : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a) (j : Fin n) :
    (z ∈ fDset a i ↔ fstep a z j ∈ fDset a i) ↔ fD i z = fD i (fstep a z j) := by
  have hz' := fstep_mem a z hz j
  unfold fDset
  rw [Finset.mem_filter, Finset.mem_filter]
  cases h1 : fD i z <;> cases h2 : fD i (fstep a z j) <;> simp [hz, hz']

lemma fD_even_all (hn : 3 ≤ n) (heven : n % 2 = 0) (a : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a)
    (j : Fin n) : fD a (fstep a z j) ≠ fD a z := by
  apply (fD_cut hn a a j z hz).mpr
  by_cases hj : j = a
  · simp [hj, heven]
  · simp [hj]

lemma fD_odd_dir (hn : 3 ≤ n) (hodd : n % 2 = 1) (a i : Fin n) (z : Finset (Fin n)) (hz : z ∈ fV a)
    (j : Fin n) : fD i (fstep a z j) ≠ fD i z ↔ j ≠ i := by
  rw [fD_cut hn a i j z hz]
  by_cases hj : j = a
  · by_cases hi : i = a
    · simp [hj, hi, hodd]
    · simp [hj, hi, hodd, Ne.symm hi]
  · simp [hj]

lemma exists_dir_cut (hn : 3 ≤ n) (a j : Fin n) : ∃ c : Fin n, ∀ z ∈ fV a, fD c (fstep a z j) ≠ fD c z := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨a, fun z hz => fD_even_all hn h a z hz j⟩
  · have h2 : 2 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
    obtain ⟨c, hc⟩ := exists_ne j
    exact ⟨c, fun z hz => (fD_odd_dir hn h a c z hz j).mpr (Ne.symm hc)⟩

lemma fmatch_sub (a : Fin n) (χ : Finset (Fin n) → Bool) (j : Fin n) (s : Bool) :
    fmatch a χ j s ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)) := by
  intro e he
  unfold fmatch at he
  rw [Finset.mem_product] at he ⊢
  exact ⟨(Finset.mem_filter.mp he.1).1, Finset.mem_univ _⟩

lemma fmatch_card (hn : 3 ≤ n) (a : Fin n) (χ : Finset (Fin n) → Bool) (j : Fin n)
    (hχ : ∀ z ∈ fV a, χ (fstep a z j) ≠ χ z) (s : Bool) : (fmatch a χ j s).card = fQ n := by
  unfold fmatch
  rw [Finset.card_product, Finset.card_singleton, mul_one]
  have h : ((fV a).filter (fun z => decide (χ z = s) = true)).card = fQ n :=
    halfcount hn a (fun z => decide (χ z = s)) (fun z => fstep a z j)
      (fun z hz => fstep_mem a z hz j) (fun z hz => fstep_fstep a z hz j)
      (fun z hz => by
        simp only [ne_eq, decide_eq_decide]
        exact d0_bool_ne _ _ s (hχ z hz))
  have hfilt : (fV a).filter (fun z => χ z = s) = (fV a).filter (fun z => decide (χ z = s) = true) :=
    Finset.filter_congr (fun z _ => by simp)
  rw [hfilt]
  exact h

lemma fmatch_price (a : Fin n) (χ : Finset (Fin n) → Bool) (j : Fin n) (s : Bool) (p : Fin n → ℕ) :
    ∑ e ∈ fmatch a χ j s, p e.2 = (fmatch a χ j s).card * p j := by
  apply Finset.sum_const_nat
  intro e he
  unfold fmatch at he
  rw [Finset.mem_product, Finset.mem_singleton] at he
  rw [he.2]

lemma fmatch_meets (hn : 3 ≤ n) (a : Fin n) (χ : Finset (Fin n) → Bool) (j : Fin n)
    (hχ : ∀ z ∈ fV a, χ (fstep a z j) ≠ χ z) (s : Bool) (D : Finset (Finset (Fin n))) (hD : D ⊆ fV a)
    (hodd : D.card % 2 = 1) : ∃ e ∈ fmatch a χ j s, (e.1 ∈ D ↔ fstep a e.1 e.2 ∈ D) := by
  obtain ⟨z, hz, hu⟩ := odd_has_uncut hn a D hD hodd j
  by_cases hs : χ z = s
  · refine ⟨(z, j), ?_, hu⟩
    unfold fmatch
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
    exact ⟨⟨hz, hs⟩, rfl⟩
  · refine ⟨(fstep a z j, j), ?_, ?_⟩
    · unfold fmatch
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
      exact ⟨⟨fstep_mem a z hz j, d0_bool_other _ _ s (hχ z hz) hs⟩, rfl⟩
    · show fstep a z j ∈ D ↔ fstep a (fstep a z j) j ∈ D
      rw [fstep_fstep a z hz j]
      exact hu.symm

lemma fmatch_disjoint (a : Fin n) (χ : Finset (Fin n) → Bool) (j j' : Fin n) (s s' : Bool)
    (h : (j, s) ≠ (j', s')) : Disjoint (fmatch a χ j s) (fmatch a χ j' s') := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold fmatch at he he'
  rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at he he'
  apply h
  have hj : j = j' := he.2.symm.trans he'.2
  have hs : s = s' := he.1.2.symm.trans he'.1.2
  rw [hj, hs]

lemma fcycle_sub (a : Fin n) (x : Finset (Fin n)) (hx : x ∈ fV a) :
    fcycle a x ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)) := by
  intro e he
  unfold fcycle at he
  rw [Finset.mem_image] at he
  obtain ⟨k, _, rfl⟩ := he
  rw [Finset.mem_product]
  exact ⟨fcyc_mem a x hx k, Finset.mem_univ _⟩

lemma fcycle_card (a : Fin n) (x : Finset (Fin n)) : (fcycle a x).card = n := by
  unfold fcycle
  rw [Finset.card_image_of_injective _ (fun k k' h => (fcyc_inj a x x k k' h).2), Finset.card_univ,
    Fintype.card_fin]

lemma fcycle_price (a : Fin n) (x : Finset (Fin n)) (p : Fin n → ℕ) :
    ∑ e ∈ fcycle a x, p e.2 = ∑ i, p i := by
  have hinj : Set.InjOn (fcyc a x) ↑(Finset.univ : Finset (Fin n)) := by
    intro k _ k' _ h
    exact (fcyc_inj a x x k k' h).2
  unfold fcycle
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro k _
  rw [fcyc_snd]

lemma fcycle_meets (hn : 3 ≤ n) (hodd : n % 2 = 1) (a : Fin n) (x : Finset (Fin n)) (hx : x ∈ fV a)
    (D : Finset (Finset (Fin n))) : ∃ e ∈ fcycle a x, (e.1 ∈ D ↔ fstep a e.1 e.2 ∈ D) := by
  obtain ⟨k, hk⟩ := fcyc_uncut hn hodd a x hx (fun z => decide (z ∈ D))
  refine ⟨fcyc a x k, ?_, ?_⟩
  · unfold fcycle
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · simpa only [decide_eq_decide] using hk

lemma fcycle_disjoint (a : Fin n) (x x' : Finset (Fin n)) (h : x ≠ x') :
    Disjoint (fcycle a x) (fcycle a x') := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold fcycle at he he'
  rw [Finset.mem_image] at he he'
  obtain ⟨k, _, rfl⟩ := he
  obtain ⟨k', _, hk'⟩ := he'
  exact h (fcyc_inj a x x' k k' hk'.symm).1

/-- A disjoint union of families that each meet every odd uncut set is good, with `r` their number. -/
lemma good_biUnion {ι : Type*} [DecidableEq ι] (a : Fin n) (I : Finset ι)
    (F : ι → Finset (Finset (Fin n) × Fin n)) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j))
    (hmeet : ∀ i ∈ I, ∀ D ⊆ fV a, D.card % 2 = 1 → ∃ e ∈ F i, (e.1 ∈ D ↔ fstep a e.1 e.2 ∈ D)) :
    fgood a (I.biUnion F) I.card := by
  unfold fgood
  intro D hD hodd
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · calc I.card = ∑ _i ∈ I, 1 := Finset.card_eq_sum_ones I
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨e, he, hu⟩ := hmeet i hi D hD hodd
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
  · intro i hi j hj hij
    exact Finset.disjoint_filter_filter (hdisj i hi j hj hij)

end goodfacts
section conj2
variable {n : ℕ}

/-- The star argument: if the even half `fDset a i` cuts every cell of a good `B`, each of its `fQ n`
vertices is touched by its own cell of `B`, so `B` costs at least `fQ n * p j`. -/
lemma d2_star (hn : 3 ≤ n) (a i : Fin n) (p : Fin n → ℕ) (j : Fin n) (hj : ∀ i, p j ≤ p i)
    (B : Finset (Finset (Fin n) × Fin n)) (hBsub : B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)))
    (hg : fgood a B 1) (hcut : ∀ e ∈ B, ¬ (e.1 ∈ fDset a i ↔ fstep a e.1 e.2 ∈ fDset a i)) :
    fQ n * p j ≤ ∑ e ∈ B, p e.2 := by
  have hB : ∀ e ∈ B, e.1 ∈ fV a := fun e he => (Finset.mem_product.mp (hBsub he)).1
  have heven : (fDset a i).card % 2 = 0 := by rw [fDset_card hn a i]; exact fQ_even hn
  have hex : ∀ y : Finset (Fin n), ∃ e : Finset (Fin n) × Fin n,
      y ∈ fDset a i → (e ∈ B ∧ (e.1 = y ∨ fstep a e.1 e.2 = y)) := by
    intro y
    by_cases hy : y ∈ fDset a i
    · have h1 := good_star hn a B hB 1 hg (fDset a i) (fDset_sub a i) heven hcut y (fDset_sub a i hy)
      obtain ⟨e, he⟩ := Finset.one_le_card.mp h1
      exact ⟨e, fun _ => Finset.mem_filter.mp he⟩
    · exact ⟨(y, a), fun h => absurd h hy⟩
  choose c hc using hex
  have hcB : ∀ y ∈ fDset a i, c y ∈ B := fun y hy => (hc y hy).1
  have hinj : ∀ y ∈ fDset a i, ∀ y' ∈ fDset a i, c y = c y' → y = y' := by
    intro y hy y' hy' hyy
    have h2 : (c y).1 = y' ∨ fstep a (c y).1 (c y).2 = y' := by rw [hyy]; exact (hc y' hy').2
    exact star_disjoint a (fDset a i) (c y) (hcut (c y) (hcB y hy)) y y' hy hy' (hc y hy).2 h2
  calc fQ n * p j = ∑ _y ∈ fDset a i, p j := by rw [Finset.sum_const, smul_eq_mul, fDset_card hn a i]
    _ ≤ ∑ y ∈ fDset a i, p (c y).2 := Finset.sum_le_sum (fun y _ => hj (c y).2)
    _ ≤ ∑ e ∈ B, p e.2 := price_ge_of_choice (fDset a i) B p c hcB hinj

theorem conj2 (hn : 3 ≤ n) (a : Fin n) (p : Fin n → ℕ) (j : Fin n) (hj : ∀ i, p j ≤ p i) (cap : ℕ) :
    (∃ B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)), fgood a B 1 ∧ ∑ e ∈ B, p e.2 ≤ cap) ↔
      (if n % 2 = 0 then fQ n * p j else min (fQ n * p j) (∑ i, p i)) ≤ cap := by
  constructor
  · rintro ⟨B, hBsub, hg, hcap⟩
    have hB : ∀ e ∈ B, e.1 ∈ fV a := fun e he => (Finset.mem_product.mp (hBsub he)).1
    split_ifs with h
    · refine le_trans (d2_star hn a a p j hj B hBsub hg ?_) hcap
      intro e he h'
      exact fD_even_all hn h a e.1 (hB e he) e.2 ((fDset_uncut hn a a e.1 (hB e he) e.2).mp h').symm
    · have hodd : n % 2 = 1 := by omega
      by_cases hall : ∀ i : Fin n, ∃ e ∈ B, e.2 = i
      · choose c hc hc2 using hall
        have hinj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ i' ∈ (Finset.univ : Finset (Fin n)),
            c i = c i' → i = i' := fun i _ i' _ hii => (hc2 i).symm.trans ((congrArg Prod.snd hii).trans (hc2 i'))
        have hle := price_ge_of_choice Finset.univ B p c (fun i _ => hc i) hinj
        have hsum : ∑ i : Fin n, p (c i).2 = ∑ i : Fin n, p i :=
          Finset.sum_congr rfl (fun i _ => congrArg p (hc2 i))
        rw [hsum] at hle
        exact le_trans (min_le_right _ _) (le_trans hle hcap)
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        refine le_trans (min_le_left _ _) (le_trans (d2_star hn a i p j hj B hBsub hg ?_) hcap)
        intro e he h'
        exact (fD_odd_dir hn hodd a i e.1 (hB e he) e.2).mpr (hi e he)
          ((fDset_uncut hn a i e.1 (hB e he) e.2).mp h').symm
  · intro h
    by_cases hQ : fQ n * p j ≤ cap
    · obtain ⟨c, hc⟩ := exists_dir_cut hn a j
      refine ⟨fmatch a (fD c) j true, fmatch_sub a (fD c) j true, ?_, ?_⟩
      · intro D hD hD1
        obtain ⟨e, he, hu⟩ := fmatch_meets hn a (fD c) j hc true D hD hD1
        exact Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
      · rw [fmatch_price, fmatch_card hn a (fD c) j hc true]
        exact hQ
    · split_ifs at h with hpar
      · exact absurd h hQ
      · have hodd : n % 2 = 1 := by omega
        have hsum : ∑ i, p i ≤ cap := by
          rcases min_le_iff.mp h with h1 | h1
          · exact absurd h1 hQ
          · exact h1
        have h0 : (∅ : Finset (Fin n)) ∈ fV a := mem_fV.mpr (by simp)
        refine ⟨fcycle a ∅, fcycle_sub a ∅ h0, ?_, ?_⟩
        · intro D _ _
          obtain ⟨e, he, hu⟩ := fcycle_meets hn hodd a ∅ h0 D
          exact Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
        · rw [fcycle_price]
          exact hsum

end conj2
section conj3
variable {n : ℕ}

/-- Ticket `(i, true)` at vertex `y` is the cell `(y, i)`; ticket `(i, false)` is `(fstep a y i, i)`. -/
def d3_tau (a : Fin n) (y : Finset (Fin n)) (s : Fin n × Bool) : Finset (Fin n) × Fin n :=
  (if s.2 then y else fstep a y s.1, s.1)

/-- The tickets at `y` whose cells lie in `B`. -/
def d3_T (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (y : Finset (Fin n)) : Finset (Fin n × Bool) :=
  (Finset.univ : Finset (Fin n × Bool)).filter (fun s => d3_tau a y s ∈ B)

/-- For even `n`, `fDset a a` cuts every cell. -/
lemma d3_cut (hn : 3 ≤ n) (heven : n % 2 = 0) (a : Fin n) (e : Finset (Fin n) × Fin n) (he : e.1 ∈ fV a) :
    ¬ (e.1 ∈ fDset a a ↔ fstep a e.1 e.2 ∈ fDset a a) := by
  rw [fDset_uncut hn a a e.1 he e.2]
  exact fun h => fD_even_all hn heven a e.1 he e.2 h.symm

lemma d3_tau_touch (a : Fin n) (y : Finset (Fin n)) (hy : y ∈ fV a) (s : Fin n × Bool) :
    (d3_tau a y s).1 = y ∨ fstep a (d3_tau a y s).1 (d3_tau a y s).2 = y := by
  obtain ⟨i, b⟩ := s
  cases b
  · right
    simp only [d3_tau, Bool.false_eq_true, ↓reduceIte]
    exact fstep_fstep a y hy i
  · left
    simp only [d3_tau, ↓reduceIte]

lemma d3_tau_inj (hn : 3 ≤ n) (a : Fin n) (E : Finset (Finset (Fin n))) (hE : E ⊆ fV a)
    (y y' : Finset (Fin n)) (hy : y ∈ E) (hy' : y' ∈ E) (s s' : Fin n × Bool)
    (hcut : ¬ ((d3_tau a y s).1 ∈ E ↔ fstep a (d3_tau a y s).1 (d3_tau a y s).2 ∈ E))
    (h : d3_tau a y s = d3_tau a y' s') : y = y' ∧ s = s' := by
  have hyy : y = y' := by
    have h2 := d3_tau_touch a y' (hE hy') s'
    rw [← h] at h2
    exact star_disjoint a E (d3_tau a y s) hcut y y' hy hy' (d3_tau_touch a y (hE hy) s) h2
  subst hyy
  refine ⟨rfl, ?_⟩
  obtain ⟨i, b⟩ := s
  obtain ⟨i', b'⟩ := s'
  simp only [d3_tau, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hne := fstep_ne (by omega) a y (hE hy) i
  cases b <;> cases b'
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1 hne
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1.symm hne
  · rfl

/-- Every cell of `B` touching `y` is the cell of a ticket at `y`, so good_star counts tickets. -/
lemma d3_star_card (hn : 3 ≤ n) (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (hB : ∀ e ∈ B, e.1 ∈ fV a)
    (r : ℕ) (hg : fgood a B r) (D0 : Finset (Finset (Fin n))) (hD0 : D0 ⊆ fV a) (heven : D0.card % 2 = 0)
    (hcut : ∀ e ∈ B, ¬ (e.1 ∈ D0 ↔ fstep a e.1 e.2 ∈ D0)) (y : Finset (Fin n)) (hy : y ∈ fV a) :
    r ≤ (d3_T a B y).card := by
  have hsub : B.filter (fun e => e.1 = y ∨ fstep a e.1 e.2 = y) ⊆ (d3_T a B y).image (d3_tau a y) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heB, h1 | h2⟩ := he
    · have key : d3_tau a y (e.2, true) = e := by
        refine Prod.ext ?_ rfl
        simp only [d3_tau, ↓reduceIte]
        exact h1.symm
      rw [Finset.mem_image]
      refine ⟨(e.2, true), ?_, key⟩
      simp only [d3_T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [key]
      exact heB
    · have key : d3_tau a y (e.2, false) = e := by
        refine Prod.ext ?_ rfl
        simp only [d3_tau, Bool.false_eq_true, ↓reduceIte]
        rw [← h2, fstep_fstep a e.1 (hB e heB) e.2]
      rw [Finset.mem_image]
      refine ⟨(e.2, false), ?_, key⟩
      simp only [d3_T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [key]
      exact heB
  exact (good_star hn a B hB r hg D0 hD0 heven hcut y hy).trans
    ((Finset.card_le_card hsub).trans Finset.card_image_le)

/-- The ticket sets at the vertices of `E` use disjoint cells of `B`. -/
lemma d3_sum_le (hn : 3 ≤ n) (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (p : Fin n → ℕ)
    (E : Finset (Finset (Fin n))) (hE : E ⊆ fV a)
    (hcut : ∀ e ∈ B, ¬ (e.1 ∈ E ↔ fstep a e.1 e.2 ∈ E)) :
    ∑ y ∈ E, ∑ s ∈ d3_T a B y, p s.1 ≤ ∑ e ∈ B, p e.2 := by
  have h := price_ge_of_choice ((E ×ˢ (Finset.univ : Finset (Fin n × Bool))).filter
    (fun q => d3_tau a q.1 q.2 ∈ B)) B p (fun q => d3_tau a q.1 q.2) ?_ ?_
  · rw [Finset.sum_filter, Finset.sum_product] at h
    simp only [d3_T, Finset.sum_filter]
    exact h
  · intro q hq
    exact (Finset.mem_filter.1 hq).2
  · rintro ⟨y, s⟩ hq ⟨y', s'⟩ hq' heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq hq'
    obtain ⟨h1, h2⟩ := d3_tau_inj hn a E hE y y' hq.1 hq'.1 s s' (hcut _ hq.2) heq
    rw [h1, h2]

lemma d3_mp (hn : 3 ≤ n) (heven : n % 2 = 0) (a : Fin n) (p : Fin n → ℕ) (r cap : ℕ)
    (B : Finset (Finset (Fin n) × Fin n)) (hBsub : B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)))
    (hg : fgood a B r) (hprice : ∑ e ∈ B, p e.2 ≤ cap) :
    ∃ T ⊆ (Finset.univ : Finset (Fin n × Bool)), T.card = r ∧ fQ n * (∑ s ∈ T, p s.1) ≤ cap := by
  have hB : ∀ e ∈ B, e.1 ∈ fV a := fun e he => (Finset.mem_product.1 (hBsub he)).1
  have hEsub : fDset a a ⊆ fV a := fDset_sub a a
  have hEcard : (fDset a a).card = fQ n := fDset_card hn a a
  have hEeven : (fDset a a).card % 2 = 0 := by rw [hEcard]; exact fQ_even hn
  have hcut : ∀ e ∈ B, ¬ (e.1 ∈ fDset a a ↔ fstep a e.1 e.2 ∈ fDset a a) :=
    fun e he => d3_cut hn heven a e (hB e he)
  have hEne : (fDset a a).Nonempty := by
    rw [← Finset.card_pos, hEcard]
    unfold fQ
    positivity
  obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image (fDset a a) (fun y => ∑ s ∈ d3_T a B y, p s.1) hEne
  have hle : fQ n * ∑ s ∈ d3_T a B y0, p s.1 ≤ cap := by
    have h := Finset.card_nsmul_le_sum (fDset a a) (fun y => ∑ s ∈ d3_T a B y, p s.1) _ hmin
    rw [smul_eq_mul, hEcard] at h
    exact h.trans ((d3_sum_le hn a B p (fDset a a) hEsub hcut).trans hprice)
  have hr : r ≤ (d3_T a B y0).card := d3_star_card hn a B hB r hg (fDset a a) hEsub hEeven hcut y0 (hEsub hy0)
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hr
  refine ⟨T, Finset.subset_univ T, hTcard, ?_⟩
  exact (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hTsub)).trans hle

lemma d3_mpr (hn : 3 ≤ n) (heven : n % 2 = 0) (a : Fin n) (p : Fin n → ℕ) (cap : ℕ)
    (T : Finset (Fin n × Bool)) (hT : fQ n * (∑ s ∈ T, p s.1) ≤ cap) :
    ∃ B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)), fgood a B T.card ∧ ∑ e ∈ B, p e.2 ≤ cap := by
  have hχ : ∀ j : Fin n, ∀ z ∈ fV a, fD a (fstep a z j) ≠ fD a z :=
    fun j z hz => fD_even_all hn heven a z hz j
  have hdisj : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      Disjoint (fmatch a (fD a) s.1 s.2) (fmatch a (fD a) t.1 t.2) := by
    intro s _ t _ hst
    exact fmatch_disjoint a (fD a) s.1 t.1 s.2 t.2 (by simpa using hst)
  refine ⟨T.biUnion (fun s => fmatch a (fD a) s.1 s.2), ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.2 (fun s _ => fmatch_sub a (fD a) s.1 s.2)
  · refine good_biUnion a T (fun s => fmatch a (fD a) s.1 s.2) hdisj ?_
    intro s _ D hD hodd
    exact fmatch_meets hn a (fD a) s.1 (hχ s.1) s.2 D hD hodd
  · rw [Finset.sum_biUnion (fun s hs t ht hst => hdisj s hs t ht hst)]
    calc ∑ s ∈ T, ∑ e ∈ fmatch a (fD a) s.1 s.2, p e.2 = ∑ s ∈ T, fQ n * p s.1 := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [fmatch_price, fmatch_card hn a (fD a) s.1 (hχ s.1) s.2]
      _ = fQ n * ∑ s ∈ T, p s.1 := by rw [Finset.mul_sum]
      _ ≤ cap := hT

theorem conj3 (hn : 3 ≤ n) (heven : n % 2 = 0) (a : Fin n) (p : Fin n → ℕ) (r cap : ℕ) :
    (∃ B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)), fgood a B r ∧ ∑ e ∈ B, p e.2 ≤ cap) ↔
      ∃ T ⊆ (Finset.univ : Finset (Fin n × Bool)), T.card = r ∧ fQ n * (∑ s ∈ T, p s.1) ≤ cap := by
  constructor
  · rintro ⟨B, hBsub, hg, hprice⟩
    exact d3_mp hn heven a p r cap B hBsub hg hprice
  · rintro ⟨T, -, rfl, hT⟩
    exact d3_mpr hn heven a p cap T hT

end conj3
section conj4
variable {n : ℕ}

/-- The folded cube has `2 · fQ n` vertices. -/
lemma d4_two_fQ (hn : 3 ≤ n) (a : Fin n) : 2 * fQ n = (fV a).card := by
  rw [card_fV]
  unfold fQ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, pow_succ]
  ring

/-- A family of fewer than `fQ n` cells misses some vertex at both ends of each of its edges. -/
lemma d4_exists_far (hn : 3 ≤ n) (a : Fin n) (B : Finset (Finset (Fin n) × Fin n)) (hB : B.card < fQ n) :
    ∃ y ∈ fV a, ∀ e ∈ B, e.1 ≠ y ∧ fstep a e.1 e.2 ≠ y := by
  have hT : (B.image (fun e => e.1) ∪ B.image (fun e => fstep a e.1 e.2)).card < (fV a).card := by
    calc (B.image (fun e => e.1) ∪ B.image (fun e => fstep a e.1 e.2)).card
        ≤ (B.image (fun e => e.1)).card + (B.image (fun e => fstep a e.1 e.2)).card :=
          Finset.card_union_le _ _
      _ ≤ B.card + B.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ < (fV a).card := by rw [← d4_two_fQ hn a]; omega
  obtain ⟨y, hy, hyT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  refine ⟨y, hy, fun e he => ⟨?_, ?_⟩⟩
  · intro h
    exact hyT (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, h⟩))
  · intro h
    exact hyT (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, h⟩))

/-- For odd `n`, the cells of `B` left uncut by `fDset a i` are exactly its direction-`i` cells. -/
lemma d4_filter_dir (hn : 3 ≤ n) (hodd : n % 2 = 1) (a i : Fin n) (B : Finset (Finset (Fin n) × Fin n))
    (hB : ∀ e ∈ B, e.1 ∈ fV a) :
    B.filter (fun e => (e.1 ∈ fDset a i ↔ fstep a e.1 e.2 ∈ fDset a i)) = B.filter (fun e => e.2 = i) := by
  apply Finset.filter_congr
  intro e he
  rw [fDset_uncut hn a i e.1 (hB e he) e.2]
  have h := fD_odd_dir hn hodd a i e.1 (hB e he) e.2
  constructor
  · intro h1
    by_contra h2
    exact (h.mpr h2) h1.symm
  · intro h2
    by_contra h1
    exact (h.mp (fun h3 => h1 h3.symm)) h2

/-- In a good-`r` family that misses a vertex, every direction carries at least `r` cells. -/
lemma d4_dir_ge (hn : 3 ≤ n) (hodd : n % 2 = 1) (a : Fin n) (B : Finset (Finset (Fin n) × Fin n))
    (hB : ∀ e ∈ B, e.1 ∈ fV a) (r : ℕ) (hg : fgood a B r) (y : Finset (Fin n)) (hy : y ∈ fV a)
    (hfar : ∀ e ∈ B, e.1 ≠ y ∧ fstep a e.1 e.2 ≠ y) (i : Fin n) :
    r ≤ (B.filter (fun e => e.2 = i)).card := by
  have h := good_avoid hn a B hB r hg (fDset a i) (fDset_sub a i)
    (by rw [fDset_card hn a i]; exact fQ_even hn) y hy hfar
  rw [d4_filter_dir hn hodd a i B hB] at h
  exact h

/-- The price of `B` splits by direction. -/
lemma d4_price_split (B : Finset (Finset (Fin n) × Fin n)) (p : Fin n → ℕ) :
    ∑ e ∈ B, p e.2 = ∑ i, (B.filter (fun e => e.2 = i)).card * p i := by
  rw [← Finset.sum_fiberwise B (fun e => e.2) (fun e => p e.2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]), Finset.sum_const,
    smul_eq_mul]

/-- The size of `B` splits by direction. -/
lemma d4_card_split (B : Finset (Finset (Fin n) × Fin n)) :
    B.card = ∑ i, (B.filter (fun e => e.2 = i)).card :=
  Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ e.2)

lemma d4_forward (hn : 3 ≤ n) (hodd : n % 2 = 1) (a : Fin n) (p : Fin n → ℕ) (r L cap : ℕ) (hL : L < fQ n)
    (B : Finset (Finset (Fin n) × Fin n)) (hBs : B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)))
    (hBc : B.card ≤ L) (hBp : ∑ e ∈ B, p e.2 ≤ cap) (hg : fgood a B r) :
    n * r ≤ L ∧ r * (∑ i, p i) ≤ cap := by
  have hB : ∀ e ∈ B, e.1 ∈ fV a := fun e he => (Finset.mem_product.mp (hBs he)).1
  obtain ⟨y, hy, hfar⟩ := d4_exists_far hn a B (lt_of_le_of_lt hBc hL)
  have hdir := d4_dir_ge hn hodd a B hB r hg y hy hfar
  constructor
  · have h1 : ∑ _i : Fin n, r ≤ ∑ i, (B.filter (fun e => e.2 = i)).card :=
      Finset.sum_le_sum (fun i _ => hdir i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← d4_card_split B] at h1
    omega
  · have h1 : ∑ i, r * p i ≤ ∑ i, (B.filter (fun e => e.2 = i)).card * p i :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (p i) (hdir i))
    rw [← Finset.mul_sum, ← d4_price_split B p] at h1
    omega

lemma d4_backward (hn : 3 ≤ n) (hodd : n % 2 = 1) (a : Fin n) (p : Fin n → ℕ) (r L cap : ℕ) (hL : L < fQ n)
    (h1 : n * r ≤ L) (h2 : r * (∑ i, p i) ≤ cap) :
    ∃ B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)), B.card ≤ L ∧ ∑ e ∈ B, p e.2 ≤ cap ∧ fgood a B r := by
  have hr : r ≤ (fV a).card := by
    have h3 := d4_two_fQ hn a
    have h4 : r ≤ n * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  obtain ⟨X, hXs, hXc⟩ := Finset.exists_subset_card_eq hr
  have hdisj : (X : Set (Finset (Fin n))).PairwiseDisjoint (fcycle a) :=
    fun x _ x' _ hxx' => fcycle_disjoint a x x' hxx'
  refine ⟨X.biUnion (fcycle a), ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, he⟩ := Finset.mem_biUnion.mp he
    exact fcycle_sub a x (hXs hx) he
  · rw [Finset.card_biUnion hdisj]
    simp only [fcycle_card, Finset.sum_const, smul_eq_mul, hXc]
    rw [Nat.mul_comm]
    exact h1
  · rw [Finset.sum_biUnion hdisj]
    simp only [fcycle_price, Finset.sum_const, smul_eq_mul, hXc]
    exact h2
  · have h := good_biUnion a X (fcycle a) (fun x _ x' _ hxx' => fcycle_disjoint a x x' hxx')
      (fun x hx D _ _ => fcycle_meets hn hodd a x (hXs hx) D)
    rw [hXc] at h
    exact h

theorem conj4 (hn : 3 ≤ n) (hodd : n % 2 = 1) (a : Fin n) (p : Fin n → ℕ) (r L cap : ℕ) (hL : L < fQ n) :
    (∃ B ⊆ fV a ×ˢ (Finset.univ : Finset (Fin n)), B.card ≤ L ∧ ∑ e ∈ B, p e.2 ≤ cap ∧ fgood a B r) ↔
      n * r ≤ L ∧ r * (∑ i, p i) ≤ cap := by
  constructor
  · rintro ⟨B, hBs, hBc, hBp, hg⟩
    exact d4_forward hn hodd a p r L cap hL B hBs hBc hBp hg
  · rintro ⟨h1, h2⟩
    exact d4_backward hn hodd a p r L cap hL h1 h2

end conj4

theorem main29 : (
∀ n : Nat, 3 ≤ n →
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let protects := fun (i : Fin n) (k : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < k → ∀ (S : W) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : W, lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = neg target x) ↔
        S = Finset.univ)
  let flip := fun (i : Fin n) (x : W) => if i ∈ x then x.erase i else insert i x
  let Q := 2^(n-2)
  let w := fun (t : Nat) (z : W) (f : W → Bool) (x : W) =>
    if x = z ∨ x = compl z then t else t/2 + (if f x then 1 else 0)
  let margin := fun (v : W → Nat) (i : Fin n) =>
    ∑ x ∈ (Finset.univ : Finset W).filter (fun x => i ∉ x), min (v x) (v (flip i x))
  ∀ (a : Fin n) (t : Nat), t % 2 = 1 →
    let V := ((Finset.univ : W).erase a).powerset
    let rep := fun x : W => if a ∈ x then compl x else x
    let split := fun (P : Finset W) (x : W) => xor (decide (rep x ∈ P)) (decide (a ∈ x))
    let readBit := fun (P : Finset W) (z : W) (i : Fin n) =>
      decide ((t*Q - margin (w t z (split P)) i) % 2 = 1)
    let cells := V ×ˢ (Finset.univ : Finset (Fin n))
    let tickets := (Finset.univ : Finset (Fin n × Bool))
    let price := fun (p : Fin n → Nat) (B : Finset (W × Fin n)) => ∑ e ∈ B, p e.2
    let errors := fun (B E : Finset (W × Fin n)) (P : Finset W) (report : W → Fin n → Bool) =>
      ((B \ E).filter (fun e => report e.1 e.2 ≠ readBit P e.1 e.2)).card
    let recovers := fun (B : Finset (W × Fin n)) (u b : Nat) =>
      ∀ E ⊆ B, E.card ≤ u → ∀ report : W → Fin n → Bool, ∀ P ⊆ V, ∀ R ⊆ V,
        errors B E P report ≤ b → errors B E R report ≤ b → P.card % 2 = R.card % 2
    (∀ P ⊆ V, ∀ z ∈ V, ∀ (i : Fin n) (k : Nat),
      protects i k (w t z (split P)) ↔ k ≤ margin (w t z (split P)) i) ∧
    (∀ (p : Fin n → Nat) (j : Fin n), (∀ i, p j ≤ p i) → ∀ cap : Nat,
      (∃ B ⊆ cells, recovers B 0 0 ∧ price p B ≤ cap) ↔
        (if n % 2 = 0 then Q * p j else min (Q * p j) (∑ i, p i)) ≤ cap) ∧
    (n % 2 = 0 → ∀ (p : Fin n → Nat) (u b cap : Nat),
      (∃ B ⊆ cells, recovers B u b ∧ price p B ≤ cap) ↔
        ∃ T ⊆ tickets, T.card = u + 2*b + 1 ∧ Q * (∑ s ∈ T, p s.1) ≤ cap) ∧
    (n % 2 = 1 → ∀ (p : Fin n → Nat) (u b L cap : Nat), L < Q →
      ((∃ B ⊆ cells, B.card ≤ L ∧ price p B ≤ cap ∧ recovers B u b) ↔
        n * (u + 2*b + 1) ≤ L ∧ (u + 2*b + 1) * (∑ i, p i) ≤ cap))

) := by
  intro n hn W compl bit neg raw protects flip Q w margin a t ht V rep split readBit cells tickets price errors recovers
  have hrb : ∀ P ⊆ fV a, ∀ z ∈ fV a, ∀ i : Fin n, freadBit a t P z i = decide ((P.card + (if i = a then 1 else 0) +
      (if z ∈ P then 1 else 0) + (if fstep a z i ∈ P then 1 else 0)) % 2 = 1) :=
    fun P hP z hz i => readBit_eq hn a t ht P hP z hz i
  have key : ∀ B ⊆ cells, ∀ u b : ℕ, recovers B u b ↔ fgood a B (u + 2 * b + 1) := by
    intro B hB u b
    have hB' : ∀ e ∈ B, e.1 ∈ fV a := fun e he => (Finset.mem_product.1 (hB he)).1
    exact frecovers_iff a (freadBit a t) hrb B hB' u b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ z _ i k
    exact protects_iff i k _
  · intro p j hj cap
    have h2 := conj2 hn a p j hj cap
    constructor
    · rintro ⟨B, hB, hr, hp⟩
      exact h2.1 ⟨B, hB, (key B hB 0 0).1 hr, hp⟩
    · intro h
      obtain ⟨B, hB, hr, hp⟩ := h2.2 h
      exact ⟨B, hB, (key B hB 0 0).2 hr, hp⟩
  · intro heven p u b cap
    have h3 := conj3 hn heven a p (u + 2 * b + 1) cap
    constructor
    · rintro ⟨B, hB, hr, hp⟩
      exact h3.1 ⟨B, hB, (key B hB u b).1 hr, hp⟩
    · intro h
      obtain ⟨B, hB, hr, hp⟩ := h3.2 h
      exact ⟨B, hB, (key B hB u b).2 hr, hp⟩
  · intro hodd p u b L cap hL
    have h4 := conj4 hn hodd a p (u + 2 * b + 1) L cap hL
    constructor
    · rintro ⟨B, hB, hc, hp, hr⟩
      exact h4.1 ⟨B, hB, hc, hp, (key B hB u b).1 hr⟩
    · intro h
      obtain ⟨B, hB, hc, hp, hr⟩ := h4.2 h
      exact ⟨B, hB, hc, hp, (key B hB u b).2 hr⟩

end PEqualNP.Outside.L_meta_171429_aux

theorem PEqualNP.Outside.L_meta_171429 : (
∀ n : Nat, 3 ≤ n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let protects := fun (i : Fin n) (k : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < k → ∀ (S : W) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : W, lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = neg target x) ↔
        S = Finset.univ)
  let flip := fun (i : Fin n) (x : W) => if i ∈ x then x.erase i else insert i x
  let Q := 2^(n-2)
  let w := fun (t : Nat) (z : W) (f : W → Bool) (x : W) =>
    if x = z ∨ x = compl z then t else t/2 + (if f x then 1 else 0)
  let margin := fun (v : W → Nat) (i : Fin n) =>
    ∑ x ∈ (Finset.univ : Finset W).filter (fun x => i ∉ x), min (v x) (v (flip i x))
  ∀ (a : Fin n) (t : Nat), t % 2 = 1 →
    let V := ((Finset.univ : W).erase a).powerset
    let rep := fun x : W => if a ∈ x then compl x else x
    let split := fun (P : Finset W) (x : W) => xor (decide (rep x ∈ P)) (decide (a ∈ x))
    let readBit := fun (P : Finset W) (z : W) (i : Fin n) =>
      decide ((t*Q - margin (w t z (split P)) i) % 2 = 1)
    let cells := V ×ˢ (Finset.univ : Finset (Fin n))
    let tickets := (Finset.univ : Finset (Fin n × Bool))
    let price := fun (p : Fin n → Nat) (B : Finset (W × Fin n)) => ∑ e ∈ B, p e.2
    let errors := fun (B E : Finset (W × Fin n)) (P : Finset W) (report : W → Fin n → Bool) =>
      ((B \ E).filter (fun e => report e.1 e.2 ≠ readBit P e.1 e.2)).card
    let recovers := fun (B : Finset (W × Fin n)) (u b : Nat) =>
      ∀ E ⊆ B, E.card ≤ u → ∀ report : W → Fin n → Bool, ∀ P ⊆ V, ∀ R ⊆ V,
        errors B E P report ≤ b → errors B E R report ≤ b → P.card % 2 = R.card % 2
    (∀ P ⊆ V, ∀ z ∈ V, ∀ (i : Fin n) (k : Nat),
      protects i k (w t z (split P)) ↔ k ≤ margin (w t z (split P)) i) ∧
    (∀ (p : Fin n → Nat) (j : Fin n), (∀ i, p j ≤ p i) → ∀ cap : Nat,
      (∃ B ⊆ cells, recovers B 0 0 ∧ price p B ≤ cap) ↔
        (if n % 2 = 0 then Q * p j else min (Q * p j) (∑ i, p i)) ≤ cap) ∧
    (n % 2 = 0 → ∀ (p : Fin n → Nat) (u b cap : Nat),
      (∃ B ⊆ cells, recovers B u b ∧ price p B ≤ cap) ↔
        ∃ T ⊆ tickets, T.card = u + 2*b + 1 ∧ Q * (∑ s ∈ T, p s.1) ≤ cap) ∧
    (n % 2 = 1 → ∀ (p : Fin n → Nat) (u b L cap : Nat), L < Q →
      ((∃ B ⊆ cells, B.card ≤ L ∧ price p B ≤ cap ∧ recovers B u b) ↔
        n * (u + 2*b + 1) ≤ L ∧ (u + 2*b + 1) * (∑ i, p i) ≤ cap))
) := by
  intro n hn
  have h := PEqualNP.Outside.L_meta_171429_aux.main29 n hn
  dsimp only at h ⊢
  convert h

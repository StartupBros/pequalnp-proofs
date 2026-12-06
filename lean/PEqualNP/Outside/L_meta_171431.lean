import Mathlib
import PEqualNP.Defs

-- Credit: namespace L_meta_171431_aux.A is lines 8-752 of the checked file
-- PEqualNP/Outside/L_meta_60341.lean, and namespace L_meta_171431_aux.B is the checked file
-- PEqualNP/Outside/L_meta_60339.lean (both pequalnp-proofs, Apache-2.0), except that 60339's
-- valid_iff and valid_iff' (which used PEqualNP.Library.Helpers.GraphSampleDistance) are replaced by
-- valid_iff_b, proved from 60341's valid_iff_sum_min; works_iff1 takes 2 <= n and main_final derives it.

namespace PEqualNP.Outside.L_meta_171431_aux.A

open Finset

def prizeVal (K y : ℕ) : ℕ :=
  (if y < K / 2 then 1 else 0) + (if y < (K + 1) / 2 then 1 else 0)

lemma prizeVal_antitone (K : ℕ) : Antitone (prizeVal K) := by
  intro x y hxy
  unfold prizeVal
  split_ifs <;> omega

lemma min_add_loss (K x : ℕ) (hx : x ≤ K) :
    min x (K - x) + ((K / 2 - x) + (x - (K + 1) / 2)) = K / 2 := by
  omega

lemma loss_step (K y : ℕ) :
    ((K / 2 - (y + 1)) + ((y + 1) - (K + 1) / 2)) + prizeVal K y =
      ((K / 2 - y) + (y - (K + 1) / 2)) + 1 := by
  unfold prizeVal
  split_ifs <;> omega

lemma loss_add_sum (K a d : ℕ) :
    ((K / 2 - (a + d)) + ((a + d) - (K + 1) / 2)) +
        ∑ r ∈ Finset.range d, prizeVal K (a + r) =
      ((K / 2 - a) + (a - (K + 1) / 2)) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← add_assoc, show a + (d + 1) = (a + d) + 1 by omega]
    have hstep := loss_step K (a + d)
    omega

lemma min_add_sum_eq (K a d : ℕ) (h : a + d ≤ K) :
    min (a + d) (K - (a + d)) + ((K / 2 - a) + (a - (K + 1) / 2)) + d =
      K / 2 + ∑ r ∈ Finset.range d, prizeVal K (a + r) := by
  have h1 := min_add_loss K (a + d) h
  have h2 := loss_add_sum K a d
  omega

lemma pair_ineq (K x1 x2 : ℕ) (h1 : x1 ≤ K) (h2 : x2 ≤ K) :
    min x1 (K - x1) + min x2 (K - x2) ≤ min x1 x2 + min (K - x1) (K - x2) := by
  omega

lemma orderEmb_val_ge {t m : ℕ} (e : Fin m ↪o Fin t) (i : Fin m) : i.val ≤ (e i).val := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 : i ≤ (e ⟨i, by omega⟩).val := ih (by omega)
    have h2 : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by show i < i + 1; omega)
    have h3 : (e ⟨i, by omega⟩).val < (e ⟨i + 1, hi⟩).val := h2
    dsimp only; omega

lemma sum_antitone_subset_le_range {t : ℕ} (g : ℕ → ℕ) (hg : Antitone g)
    (S : Finset (Fin t)) :
    S.sum (fun r => g r.val) ≤ ∑ r ∈ Finset.range S.card, g r := by
  let e : Fin S.card ↪o Fin t := S.orderEmbOfFin rfl
  have himg : (Finset.univ : Finset (Fin S.card)).image (fun i => e i) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · intro hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hmem with ⟨i, hi⟩
      exact ⟨i, hi⟩
  calc
    S.sum (fun r => g r.val)
      = ((Finset.univ : Finset (Fin S.card)).image (fun i => e i)).sum (fun r => g r.val) := by
          rw [himg]
    _ = ∑ i : Fin S.card, g (e i).val :=
          Finset.sum_image (fun a _ b _ hab => e.injective hab)
    _ ≤ ∑ i : Fin S.card, g i.val :=
          Finset.sum_le_sum (fun i _ => hg (orderEmb_val_ge e i))
    _ = ∑ r ∈ Finset.range S.card, g r := by
          rw [Finset.sum_fin_eq_sum_range (fun i : Fin S.card => g i.val)]
          exact Finset.sum_congr rfl (fun r hr => by simp [Finset.mem_range.mp hr])

section SelfContainedKeeps

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

private lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

private lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih, List.length_append]
    simp; omega

private lemma wiresFrom_getD_prefix (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih _ (by rw [List.length_append]; simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (hle : ∀ k, w1.getD k false ≤ w2.getD k false) :
    ∀ k, (wiresFrom gs w1).getD k false ≤ (wiresFrom gs w2).getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hmono g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')
    have hval : g.op.eval (g.inputs.map fun i => w1.getD i false) ≤
        g.op.eval (g.inputs.map fun i => w2.getD i false) := by
      rcases hg with hop | hop
      · rw [hop]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, Bool.le_iff_imp]
        intro h1 b hb
        rcases hb with ⟨i, hi, rfl⟩
        have hbi : w1.getD i false = true := h1 _ ⟨i, hi, rfl⟩
        have := hle i
        rw [hbi] at this
        exact Bool.le_iff_imp.mp this rfl
      · rw [hop]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, Bool.le_iff_imp]
        rintro ⟨b, ⟨i, hi, rfl⟩, hbi⟩
        have := hle i
        rw [hbi] at this
        exact ⟨w2.getD i false, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp this rfl⟩
    rw [wiresFrom_cons, wiresFrom_cons]
    refine ih hgs _ _ (by simp [hlen]) (fun k => ?_)
    by_cases hk : k < w1.length
    · have hk2 : k < w2.length := hlen ▸ hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_append_left hk2]
      exact hle k
    · by_cases heq : k = w1.length
      · subst heq
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, hlen,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        simpa using hval
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega : (w1 ++ [_]).length ≤ k),
          List.getElem?_eq_none (by simp; omega : (w2 ++ [_]).length ≤ k)]
        exact le_rfl

private def appendFold (op : GateOp) (Llen : ℕ) : List Gate → ℕ → List ℕ → List Gate × ℕ
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let idx := Llen + gs.length
    appendFold op Llen (gs ++ [⟨op, [acc, w]⟩]) idx ws

private lemma appendFold_spec (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (Llen : ℕ) (gs : List Gate) (acc : ℕ) (ws : List ℕ)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hrb : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j)
    (hacc : acc < Llen + gs.length)
    (hws : ∀ w ∈ ws, w < Llen + gs.length) :
    let res := appendFold op Llen gs acc ws
    (∃ extra, res.1 = gs ++ extra) ∧
    (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    (∀ j < res.1.length, ∀ i ∈ (res.1.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j) ∧
    res.2 < Llen + res.1.length ∧
    ∀ inp : List Bool, inp.length = Llen →
      (wiresFrom res.1 inp).getD res.2 false =
        ws.foldl (fun b w => op.eval [b, (wiresFrom gs inp).getD w false])
          ((wiresFrom gs inp).getD acc false) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨⟨[], by simp [appendFold]⟩, hmono, hrb, hacc, fun inp _ => rfl⟩
  | cons w ws ih =>
    set gnew : Gate := ⟨op, [acc, w]⟩
    set gs' := gs ++ [gnew]
    set idx := Llen + gs.length
    have hmono' : ∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hmono g h1
      · rw [List.mem_singleton.mp h2]
        exact ⟨by rcases hop with rfl | rfl <;> simp [gnew], by simp [gnew]⟩
    have hrb' : ∀ j < gs'.length, ∀ i ∈ (gs'.getD j ⟨GateOp.and, []⟩).inputs, i < Llen + j := by
      intro j hj i hi
      by_cases hjlt : j < gs.length
      · have hget : gs'.getD j ⟨GateOp.and, []⟩ = gs.getD j ⟨GateOp.and, []⟩ := by
          simp only [gs', List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
        rw [hget] at hi
        exact hrb j hjlt i hi
      · have hjeq : j = gs.length := by simp only [gs', List.length_append, List.length_singleton] at hj; omega
        subst hjeq
        have hget : gs'.getD gs.length ⟨GateOp.and, []⟩ = gnew := by
          simp only [gs', List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hget] at hi
        simp only [gnew, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h <;> rw [h]
        · exact hacc
        · exact hws w (List.mem_cons_self ..)
    have hacc' : idx < Llen + gs'.length := by simp [idx, gs']
    have hws' : ∀ w' ∈ ws, w' < Llen + gs'.length := fun w' hw' => by
      have := hws w' (List.mem_cons_of_mem _ hw')
      simp only [gs', List.length_append, List.length_singleton]; omega
    obtain ⟨⟨extra, hextra⟩, hm, hr, hout, heval⟩ := ih gs' idx hmono' hrb' hacc' hws'
    refine ⟨⟨gnew :: extra, by simpa [appendFold, gs', List.append_assoc] using hextra⟩, hm, hr, hout, ?_⟩
    intro inp hinp
    change (wiresFrom (appendFold op Llen gs' idx ws).1 inp).getD (appendFold op Llen gs' idx ws).2 false = _
    rw [heval inp hinp]
    have hpref : ∀ k < Llen + gs.length, (wiresFrom gs' inp).getD k false = (wiresFrom gs inp).getD k false := by
      intro k hk
      rw [show gs' = gs ++ [gnew] from rfl, wiresFrom_append]
      exact wiresFrom_getD_prefix [gnew] (wiresFrom gs inp) k (by rw [wiresFrom_length, hinp]; exact hk)
    have hidx_val : (wiresFrom gs' inp).getD idx false =
        op.eval [(wiresFrom gs inp).getD acc false, (wiresFrom gs inp).getD w false] := by
      rw [show gs' = gs ++ [gnew] from rfl, wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
      have hlen : (wiresFrom gs inp).length = idx := by rw [wiresFrom_length, hinp]
      simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp [gnew]
    rw [hidx_val]
    have hfold_eq : ∀ (l : List ℕ) (b : Bool), (∀ x ∈ l, x < Llen + gs.length) →
        l.foldl (fun b x => op.eval [b, (wiresFrom gs' inp).getD x false]) b =
        l.foldl (fun b x => op.eval [b, (wiresFrom gs inp).getD x false]) b := by
      intro l
      induction l with
      | nil => intro b _; rfl
      | cons x xs ih2 =>
        intro b hxl
        simp only [List.foldl_cons]
        rw [hpref x (hxl x (List.mem_cons_self ..))]
        exact ih2 _ (fun y hy => hxl y (List.mem_cons_of_mem _ hy))
    exact hfold_eq ws _ (fun y hy => hws y (List.mem_cons_of_mem _ hy))

private lemma foldl_and_eq (l : List ℕ) (val : ℕ → Bool) (b : Bool) :
    l.foldl (fun acc w => GateOp.and.eval [acc, val w]) b =
      (b && l.all (fun w => val w)) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    cases b <;> cases val x <;> simp

open scoped Classical in
private lemma keeps_iff {n : ℕ} (A : Finset (Finset (Fin n))) :
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    (∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : Circuit,
        Monotone2 C ∧ ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
    ∀ j : Fin n, ∃ u ∈ A, j ∉ u ∧ insert j u ∈ A := by
  dsimp only
  let W := Finset (Fin n)
  let bit : Fin n → W → Bool := fun i x => decide (i ∈ x)
  let neg : Fin n → W → Bool := fun i x => !(bit i x)
  set raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  set need : Finset (W → Bool) := Finset.univ.image neg
  constructor
  · intro hkeeps j
    by_contra hno
    push_neg at hno
    set S : W := Finset.univ.erase j
    set L : List (W → Bool) := (raw ∪ S.image neg).toList
    have hmemL : ∀ f : W → Bool, f ∈ raw ∪ S.image neg →
        ∃ k < L.length, ∀ x : W, (L.map (fun g => g x)).getD k false = f x := by
      intro f hf
      have hfL : f ∈ L := Finset.mem_toList.mpr hf
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfL
      refine ⟨k, hk, fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]
    have hfalse_mem : (fun _ : W => false) ∈ raw ∪ S.image neg :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have htrue_mem : (fun _ : W => true) ∈ raw ∪ S.image neg :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hbit_mem : ∀ i : Fin n, bit i ∈ raw ∪ S.image neg := fun i =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hneg_mem : ∀ i : Fin n, i ≠ j → neg i ∈ raw ∪ S.image neg := fun i hij =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
    obtain ⟨kF, hkF, hkF_val⟩ := hmemL _ hfalse_mem
    obtain ⟨kT, hkT, hkT_val⟩ := hmemL _ htrue_mem
    let kBit : Fin n → ℕ := fun i => Classical.choose (hmemL _ (hbit_mem i))
    have hkBit_spec : ∀ i : Fin n, kBit i < L.length ∧ ∀ x, (L.map (fun g => g x)).getD (kBit i) false = bit i x :=
      fun i => Classical.choose_spec (hmemL _ (hbit_mem i))
    let kNeg : ∀ i : Fin n, i ≠ j → ℕ := fun i h => Classical.choose (hmemL _ (hneg_mem i h))
    have hkNeg_spec : ∀ (i : Fin n) (h : i ≠ j), kNeg i h < L.length ∧
        ∀ x, (L.map (fun g => g x)).getD (kNeg i h) false = neg i x :=
      fun i h => Classical.choose_spec (hmemL _ (hneg_mem i h))
    have hbuild_dnf : ∀ (xs : List W) (gs : List Gate),
        (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
        (∀ idx < gs.length, ∀ i ∈ (gs.getD idx ⟨GateOp.and, []⟩).inputs, i < L.length + idx) →
        ∃ (gs' : List Gate) (out : ℕ),
          (∃ extra, gs' = gs ++ extra) ∧
          (∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
          (∀ idx < gs'.length, ∀ i ∈ (gs'.getD idx ⟨GateOp.and, []⟩).inputs, i < L.length + idx) ∧
          out < L.length + gs'.length ∧
          ∀ z : W, (wiresFrom gs' (L.map (fun g => g z))).getD out false =
            xs.any (fun u => decide (∀ i : Fin n, i ≠ j → (i ∈ z ↔ i ∈ u))) := by
      intro xs
      induction xs with
      | nil =>
        intro gs hm hr
        refine ⟨gs, kF, ⟨[], by simp⟩, hm, hr, by omega, fun z => ?_⟩
        rw [wiresFrom_getD_prefix gs _ kF (by simp [hkF]), hkF_val z]
        rfl
      | cons u rest ih =>
        intro gs hm hr
        let litIdx : List ℕ := S.attach.toList.map (fun ⟨i, hi⟩ =>
          if i ∈ u then kBit i else kNeg i (Finset.mem_erase.mp hi).1)
        have hlit_lt : ∀ w ∈ litIdx, w < L.length + gs.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨⟨i, hi⟩, _, rfl⟩
          dsimp only
          split_ifs
          · have := (hkBit_spec i).1; omega
          · have := (hkNeg_spec i (Finset.mem_erase.mp hi).1).1; omega
        have hlit_val : ∀ z : W,
            litIdx.all (fun w => (wiresFrom gs (L.map (fun g => g z))).getD w false) =
              decide (∀ i : Fin n, i ≠ j → (i ∈ z ↔ i ∈ u)) := by
          intro z
          apply Bool.eq_iff_iff.mpr
          simp only [litIdx, List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_attach,
            forall_const, decide_eq_true_eq, Function.comp_def, Subtype.forall]
          constructor
          · intro hall i hij
            have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
            have h1 := hall i hiS
            by_cases hiu : i ∈ u
            · rw [if_pos hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkBit_spec i).1]),
                (hkBit_spec i).2 z] at h1
              simp only [bit, decide_eq_true_eq] at h1
              exact ⟨fun _ => hiu, fun _ => h1⟩
            · rw [if_neg hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkNeg_spec i hij).1]),
                (hkNeg_spec i hij).2 z] at h1
              simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not] at h1
              exact ⟨fun h => False.elim (h1 h), fun h => False.elim (hiu h)⟩
          · intro hiff i hiS
            have hij : i ≠ j := (Finset.mem_erase.mp hiS).1
            by_cases hiu : i ∈ u
            · rw [if_pos hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkBit_spec i).1]),
                (hkBit_spec i).2 z]
              simp only [bit, decide_eq_true_eq]
              exact (hiff i hij).mpr hiu
            · rw [if_neg hiu, wiresFrom_getD_prefix gs _ _ (by simp [(hkNeg_spec i hij).1]),
                (hkNeg_spec i hij).2 z]
              simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not]
              exact fun h => hiu ((hiff i hij).mp h)
        obtain ⟨⟨ex1, hex1⟩, hm1, hr1, hout1, hev1⟩ :=
          appendFold_spec GateOp.and (Or.inl rfl) L.length gs kT litIdx hm hr (by omega) hlit_lt
        set gs1 := (appendFold GateOp.and L.length gs kT litIdx).1
        set out1 := (appendFold GateOp.and L.length gs kT litIdx).2
        obtain ⟨gs2, out2, ⟨ex2, hex2⟩, hm2, hr2, hout2, hev2⟩ := ih gs1 hm1 hr1
        have hout1_lt2 : out1 < L.length + gs2.length := by
          rw [hex2, List.length_append]; omega
        obtain ⟨⟨ex3, hex3⟩, hm3, hr3, hout3, hev3⟩ :=
          appendFold_spec GateOp.or (Or.inr rfl) L.length gs2 out1 [out2] hm2 hr2 hout1_lt2
            (fun w hw => by rw [List.mem_singleton.mp hw]; exact hout2)
        refine ⟨(appendFold GateOp.or L.length gs2 out1 [out2]).1,
          (appendFold GateOp.or L.length gs2 out1 [out2]).2,
          ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
          hm3, hr3, hout3, fun z => ?_⟩
        rw [hev3 (L.map (fun g => g z)) (by simp)]
        simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, List.any_cons]
        have hv1 : (wiresFrom gs2 (L.map (fun g => g z))).getD out1 false =
            decide (∀ i : Fin n, i ≠ j → (i ∈ z ↔ i ∈ u)) := by
          rw [hex2, wiresFrom_append,
            wiresFrom_getD_prefix ex2 _ out1 (by rw [wiresFrom_length, List.length_map]; exact hout1)]
          have h := hev1 (L.map (fun g => g z)) (by simp)
          rw [foldl_and_eq, wiresFrom_getD_prefix gs _ kT (by simp [hkT]), hkT_val z,
            Bool.true_and, hlit_val z] at h
          exact h
        rw [hv1, hev2 z]
    let A0 : List W := (A.filter (fun u => j ∉ u)).toList
    obtain ⟨gs, out, _, hm, hr, hout, hev⟩ := hbuild_dnf A0 [] (by simp) (by simp)
    let C : Circuit := ⟨gs, out⟩
    have hRB : ReadsBack L.length C := by
      intro idx hidx i hi
      have hga : gateAt C idx = gs.getD idx ⟨GateOp.and, []⟩ := by
        simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [hga] at hi
      exact hr idx hidx i hi
    have hcomp : ∀ f ∈ need, ∃ idx < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD idx false = f x := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      by_cases hij : i = j
      · subst hij
        refine ⟨out, hout, fun z hzA => ?_⟩
        change (wiresFrom gs (L.map (fun g => g z))).getD out false = neg i z
        rw [hev z]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, A0, Finset.mem_toList, Finset.mem_filter,
          decide_eq_true_eq, neg, bit, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨u, ⟨huA, hiu⟩, hiff⟩
          intro hiz
          have heq : z = insert i u := by
            ext k
            by_cases hki : k = i
            · subst hki; exact iff_of_true hiz (Finset.mem_insert_self k u)
            · rw [hiff k hki]
              exact ⟨Finset.mem_insert_of_mem, fun h => (Finset.mem_insert.mp h).resolve_left hki⟩
          exact hno u huA hiu (heq ▸ hzA)
        · intro hiz
          exact ⟨z, ⟨hzA, hiz⟩, fun _ _ => Iff.rfl⟩
      · refine ⟨kNeg i hij, by have := (hkNeg_spec i hij).1; simp only [Circuit.size, C]; omega,
          fun z _ => ?_⟩
        change (wiresFrom gs (L.map (fun g => g z))).getD (kNeg i hij) false = neg i z
        rw [wiresFrom_getD_prefix gs _ _ (by simp [(hkNeg_spec i hij).1]), (hkNeg_spec i hij).2 z]
    have htrue := (hkeeps S C.size).mp ⟨C, hm, hRB, hout, le_rfl, hcomp⟩
    have hjS : j ∈ S := htrue.1 j
    exact (Finset.mem_erase.mp hjS).1 rfl
  · intro hexists S p
    set L : List (W → Bool) := (raw ∪ S.image neg).toList
    constructor
    · rintro ⟨C, hmono, _, _, _, hcomp⟩
      have hSall : ∀ i : Fin n, i ∈ S := by
        intro j
        by_contra hjS
        obtain ⟨u, huA, hju, hiuA⟩ := hexists j
        obtain ⟨k, _, hk⟩ := hcomp (neg j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hinp_le : ∀ m, (L.map (fun g => g u)).getD m false ≤
            (L.map (fun g => g (insert j u))).getD m false := by
          intro m
          by_cases hm : m < L.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
            have hmem : L[m] ∈ raw ∪ S.image neg := Finset.mem_toList.mp (List.getElem_mem hm)
            rcases Finset.mem_union.mp hmem with hraw | hneg
            · rcases Finset.mem_union.mp hraw with hc | hb
              · rcases Finset.mem_insert.mp hc with h | h
                · rw [h]
                · rw [Finset.mem_singleton.mp h]
              · rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
                rw [← hi]; simp only [bit, Bool.le_iff_imp, decide_eq_true_eq]
                exact fun h => Finset.mem_insert_of_mem h
            · rcases Finset.mem_image.mp hneg with ⟨i, hiS, hi⟩
              have hij : i ≠ j := fun h => hjS (h ▸ hiS)
              have hmem_ins : (i ∈ insert j u) ↔ (i ∈ u) := by simp [hij]
              rw [← hi]; simp only [neg, bit, hmem_ins]; exact le_rfl
          · simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega : (L.map (fun g => g u)).length ≤ m),
              List.getElem?_eq_none (by simp; omega : (L.map (fun g => g (insert j u))).length ≤ m)]
            exact le_rfl
        have hmono' : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
          intro g hg
          have h := (hmono g hg).1
          simpa using h
        have hwire_le := wiresFrom_mono C.gates hmono' _ _ (by simp) hinp_le k
        have h1 : (C.wires (L.map (fun g => g u))).getD k false = true := by
          rw [hk u huA]; simp [neg, bit, hju]
        have h2 : (C.wires (L.map (fun g => g (insert j u)))).getD k false = false := by
          rw [hk (insert j u) hiuA]
          have hmem : j ∈ insert j u := Finset.mem_insert_self j u
          show (!decide (j ∈ insert j u)) = false
          rw [decide_eq_true hmem]; rfl
        change (wiresFrom C.gates (L.map (fun g => g u))).getD k false = true at h1
        change (wiresFrom C.gates (L.map (fun g => g (insert j u)))).getD k false = false at h2
        rw [h1, h2] at hwire_le
        exact absurd (Bool.le_iff_imp.mp hwire_le rfl) (by decide)
      have hScard : S.card = n := by
        have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hSall
        rw [this, Finset.card_univ, Fintype.card_fin]
      exact ⟨hSall, by omega⟩
    · rintro ⟨hSall, _⟩
      have hLpos : 0 < L.length := by
        have hmem : (fun _ : W => false) ∈ L := Finset.mem_toList.mpr
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
        exact List.length_pos_of_mem hmem
      refine ⟨⟨[], 0⟩, fun _ hg => by simp at hg, fun j hj => by simp at hj,
        by simp [Circuit.size, hLpos], by simp [Circuit.size], ?_⟩
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      have hmem : neg i ∈ L := Finset.mem_toList.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hSall i)))
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨k, by simp [Circuit.size, hk], fun x _ => ?_⟩
      simp only [Circuit.wires, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hget]

end SelfContainedKeeps

open scoped Classical in
lemma valid_iff_sum_min {n : ℕ} (b : Fin n) (_hn : 2 ≤ n)
    (row : Fin (2 ^ (n - 1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (K D : ℕ) (w : Finset (Fin n) → ℕ)
    (hsumK : ∀ i : Fin (2 ^ (n - 1)), w (row i).val + w (insert b (row i).val) = K) :
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p
    (∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))) ↔
    D ≤ ∑ i : Fin (2 ^ (n - 1)), min (w (row i).val) (K - w (row i).val) := by
  dsimp only
  let P := 2 ^ (n - 1)
  set lo : Fin P → Finset (Fin n) := fun i => (row i).val
  set hi : Fin P → Finset (Fin n) := fun i => insert b (lo i)
  have hlo_nb : ∀ i : Fin P, b ∉ lo i := fun i => (row i).2
  have hhi_b : ∀ i : Fin P, b ∈ hi i := fun i => Finset.mem_insert_self b (lo i)
  have hlo_inj : Function.Injective lo := fun i j h => row.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := by
    intro i j h
    apply hlo_inj
    change insert b (lo i) = insert b (lo j) at h
    have h1 : (insert b (lo i)).erase b = lo i := Finset.erase_insert (hlo_nb i)
    have h2 : (insert b (lo j)).erase b = lo j := Finset.erase_insert (hlo_nb j)
    rw [← h1, ← h2, h]
  have hw_hi : ∀ i : Fin P, w (hi i) = K - w (lo i) := fun i => by
    have := hsumK i; change w (lo i) + w (hi i) = K at this; omega
  have hsumW : ∀ g : Finset (Fin n) → ℕ,
      (∑ x : Finset (Fin n), g x) = ∑ i : Fin P, (g (lo i) + g (hi i)) := by
    intro g
    set L0 := Finset.univ.filter (fun x : Finset (Fin n) => b ∉ x)
    set L1 := Finset.univ.filter (fun x : Finset (Fin n) => b ∈ x)
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : L0 ∪ L1 = Finset.univ := by
      ext x; simp only [L0, L1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hL0 : L0 = Finset.univ.image lo := by
      ext x
      simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨row.symm ⟨x, hx⟩, congrArg Subtype.val (row.apply_symm_apply ⟨x, hx⟩)⟩
      · rintro ⟨i, rfl⟩; exact hlo_nb i
    have hL1 : L1 = Finset.univ.image hi := by
      ext x
      simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        have hnb : b ∉ x.erase b := Finset.notMem_erase b x
        refine ⟨row.symm ⟨x.erase b, hnb⟩, ?_⟩
        change insert b (row (row.symm ⟨x.erase b, hnb⟩)).val = x
        rw [row.apply_symm_apply]
        exact Finset.insert_erase hx
      · rintro ⟨i, rfl⟩; exact hhi_b i
    rw [← hunion, Finset.sum_union hdisj, hL0, hL1,
      Finset.sum_image (fun a _ b _ h => hlo_inj h),
      Finset.sum_image (fun a _ b _ h => hhi_inj h),
      Finset.sum_add_distrib]
  have hsumW_j : ∀ (j : Fin n) (g : Finset (Fin n) → ℕ),
      (∑ x : Finset (Fin n), g x) =
        (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum (fun u => g u + g (insert j u)) := by
    intro j g
    set L0 := Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)
    set L1 := Finset.univ.filter (fun u : Finset (Fin n) => j ∈ u)
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : L0 ∪ L1 = Finset.univ := by
      ext x; simp only [L0, L1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hL1 : L1 = L0.image (fun u => insert j u) := by
      ext x
      simp only [L0, L1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x.erase j, Finset.notMem_erase j x, Finset.insert_erase hx⟩
      · rintro ⟨u, _, rfl⟩; exact Finset.mem_insert_self j u
    have hinj : Set.InjOn (fun u : Finset (Fin n) => insert j u) (↑L0 : Set (Finset (Fin n))) := by
      intro u1 h1 u2 h2 heq
      have h1' : j ∉ u1 := (Finset.mem_filter.mp h1).2
      have h2' : j ∉ u2 := (Finset.mem_filter.mp h2).2
      have := congrArg (fun s => s.erase j) heq
      rwa [Finset.erase_insert h1', Finset.erase_insert h2'] at this
    rw [← hunion, Finset.sum_union hdisj, hL1, Finset.sum_image hinj, Finset.sum_add_distrib]
  set M := ∑ i : Fin P, min (w (lo i)) (K - w (lo i))
  have hpair_b : (Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u)).sum
      (fun u => min (w u) (w (insert b u))) = M := by
    have hdom : Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u) = Finset.univ.image lo := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨row.symm ⟨x, hx⟩, congrArg Subtype.val (row.apply_symm_apply ⟨x, hx⟩)⟩
      · rintro ⟨i, rfl⟩; exact hlo_nb i
    rw [hdom, Finset.sum_image (fun i _ j _ h => hlo_inj h)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change min (w (lo i)) (w (hi i)) = min (w (lo i)) (K - w (lo i))
    rw [hw_hi i]
  have hM_le_pair : ∀ j : Fin n, M ≤ (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum
      (fun u => min (w u) (w (insert j u))) := by
    intro j
    by_cases hjb : j = b
    · subst hjb; rw [hpair_b]
    · let tog : Finset (Fin n) → Finset (Fin n) := fun u => if j ∈ u then u.erase j else insert j u
      have htog_nb : ∀ u, b ∉ u → b ∉ tog u := by
        intro u hu; dsimp only [tog]; split_ifs with hj
        · exact fun h => hu (Finset.mem_of_mem_erase h)
        · exact fun h => (Finset.mem_insert.mp h).elim (fun hbj => hjb hbj.symm) hu
      have htog_inv : ∀ u, tog (tog u) = u := by
        intro u; dsimp only [tog]
        by_cases hj : j ∈ u
        · rw [if_pos hj, if_neg (Finset.notMem_erase j u), Finset.insert_erase hj]
        · rw [if_neg hj, if_pos (Finset.mem_insert_self j u), Finset.erase_insert hj]
      let f : Fin P → Fin P := fun i => row.symm ⟨tog (lo i), htog_nb (lo i) (hlo_nb i)⟩
      have hfinv : Function.Involutive f := by
        intro i; apply hlo_inj
        change (row (row.symm ⟨tog (row (row.symm ⟨tog (lo i), _⟩)).val, _⟩)).val = lo i
        simp only [Equiv.apply_symm_apply, htog_inv]
      let fl : Equiv.Perm (Fin P) := hfinv.toPerm f
      have hlo_fl : ∀ i, lo (fl i) = tog (lo i) := fun i =>
        congrArg Subtype.val (row.apply_symm_apply ⟨tog (lo i), htog_nb (lo i) (hlo_nb i)⟩)
      have hmem : ∀ i, j ∈ lo (fl i) ↔ j ∉ lo i := by
        intro i; rw [hlo_fl i]; dsimp only [tog]
        by_cases hj : j ∈ lo i
        · rw [if_pos hj]; simp [hj]
        · rw [if_neg hj]; simp [hj]
      set S0 := Finset.univ.filter (fun i : Fin P => j ∉ lo i)
      set S1 := Finset.univ.filter (fun i : Fin P => j ∈ lo i)
      have hS_disj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hS_union : S0 ∪ S1 = Finset.univ := by
        ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hS1_eq : S1 = S0.image fl := by
        ext i
        simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi; refine ⟨fl i, ?_, hfinv i⟩
          have := hmem (fl i); rw [show fl (fl i) = i from hfinv i] at this; exact this.mp hi
        · rintro ⟨i0, hi0, rfl⟩; exact (hmem i0).mpr hi0
      have hM_split : M = ∑ i ∈ S0, (min (w (lo i)) (K - w (lo i)) +
          min (w (lo (fl i))) (K - w (lo (fl i)))) := by
        unfold M
        rw [← hS_union, Finset.sum_union hS_disj, hS1_eq,
          Finset.sum_image (fun a _ b _ h => fl.injective h), Finset.sum_add_distrib]
      have hR_split : (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum
          (fun u => min (w u) (w (insert j u))) =
          ∑ i ∈ S0, (min (w (lo i)) (w (lo (fl i))) + min (K - w (lo i)) (K - w (lo (fl i)))) := by
        have hsum_all := hsumW (fun u => if j ∉ u then min (w u) (w (insert j u)) else 0)
        rw [← Finset.sum_filter] at hsum_all
        rw [hsum_all]
        have hS0_sum : (∑ i : Fin P,
            ((if j ∉ lo i then min (w (lo i)) (w (insert j (lo i))) else 0) +
             (if j ∉ hi i then min (w (hi i)) (w (insert j (hi i))) else 0))) =
            ∑ i ∈ S0, (min (w (lo i)) (w (insert j (lo i))) +
              min (w (hi i)) (w (insert j (hi i)))) := by
          rw [← Finset.sum_subset (Finset.subset_univ S0)]
          · refine Finset.sum_congr rfl (fun i hiS0 => ?_)
            have hjlo : j ∉ lo i := (Finset.mem_filter.mp hiS0).2
            have hjhi : j ∉ hi i := fun h => (Finset.mem_insert.mp h).elim hjb hjlo
            rw [if_pos hjlo, if_pos hjhi]
          · intro i _ hiS0
            have hjlo : j ∈ lo i := by
              by_contra h; exact hiS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hjhi : j ∈ hi i := Finset.mem_insert_of_mem hjlo
            simp [hjlo, hjhi]
        rw [hS0_sum]
        refine Finset.sum_congr rfl (fun i hiS0 => ?_)
        have hjlo : j ∉ lo i := (Finset.mem_filter.mp hiS0).2
        have h1 : lo (fl i) = insert j (lo i) := by rw [hlo_fl i]; dsimp only [tog]; rw [if_neg hjlo]
        have h2 : hi (fl i) = insert j (hi i) := by
          change insert b (lo (fl i)) = insert j (insert b (lo i))
          rw [h1, Finset.insert_comm]
        rw [← h1, ← h2, hw_hi i, hw_hi (fl i)]
      rw [hM_split, hR_split]
      refine Finset.sum_le_sum (fun i _ => pair_ineq K (w (lo i)) (w (lo (fl i)))
        (by have := hsumK i; change w (lo i) + w (hi i) = K at this; omega)
        (by have := hsumK (fl i); change w (lo (fl i)) + w (hi (fl i)) = K at this; omega))
  have hvalid_simp : (∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
      (∀ (S : Finset (Fin n)) (p : Nat),
        let L := (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x))) ∪
          S.image (fun i x => !(decide (i ∈ x)))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ Finset.univ.image (fun i x => !(decide (i ∈ x))), ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p)) ↔
      ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
        ∀ j : Fin n, ∃ u : Finset (Fin n), j ∉ u ∧ lost u < w u ∧ lost (insert j u) < w (insert j u) := by
    constructor <;> intro h lost hlt
    · have hk := (keeps_iff (Finset.univ.filter (fun x => lost x < w x))).mp (h lost hlt)
      intro j
      obtain ⟨u, hu, hju, hiu⟩ := hk j
      exact ⟨u, hju, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hiu).2⟩
    · refine (keeps_iff (Finset.univ.filter (fun x => lost x < w x))).mpr (fun j => ?_)
      obtain ⟨u, hju, h1, h2⟩ := h lost hlt j
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hju,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  rw [hvalid_simp]
  constructor
  · intro hvalid
    by_contra hlt
    push_neg at hlt
    let lost : Finset (Fin n) → ℕ := fun u =>
      if b ∉ u then (if w u ≤ w (insert b u) then w u else 0)
      else (if w (u.erase b) ≤ w u then 0 else w u)
    have hsum_lost : (∑ x : Finset (Fin n), lost x) = M := by
      rw [hsumW_j b lost, ← hpair_b]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hbu : b ∉ u := (Finset.mem_filter.mp hu).2
      have hbi : b ∈ insert b u := Finset.mem_insert_self b u
      have her : (insert b u).erase b = u := Finset.erase_insert hbu
      dsimp only [lost]
      rw [if_pos hbu, if_neg (not_not.mpr hbi), her]
      by_cases hle : w u ≤ w (insert b u)
      · rw [if_pos hle, if_pos hle, add_zero, min_eq_left hle]
      · rw [if_neg hle, if_neg hle, zero_add, min_eq_right (le_of_not_ge hle)]
    obtain ⟨u, hbu, h1, h2⟩ := hvalid lost (hsum_lost.symm ▸ hlt) b
    have hbi : b ∈ insert b u := Finset.mem_insert_self b u
    have her : (insert b u).erase b = u := Finset.erase_insert hbu
    dsimp only [lost] at h1 h2
    rw [if_pos hbu] at h1
    rw [if_neg (not_not.mpr hbi), her] at h2
    by_cases hle : w u ≤ w (insert b u)
    · rw [if_pos hle] at h1; omega
    · rw [if_neg hle] at h2; omega
  · intro hDM lost hlt j
    by_contra hno
    push_neg at hno
    have hpair_le : (Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u)).sum
        (fun u => min (w u) (w (insert j u))) ≤ ∑ x : Finset (Fin n), lost x := by
      rw [hsumW_j j lost]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hju : j ∉ u := (Finset.mem_filter.mp hu).2
      by_cases h1 : lost u < w u
      · have h2 := hno u hju h1; omega
      · omega
    have hjM := hM_le_pair j
    omega


end PEqualNP.Outside.L_meta_171431_aux.A

namespace PEqualNP.Outside.L_meta_171431_aux.B

def adjS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x y : Fin v) : Prop :=
  x ∉ S ∧ y ∉ S ∧ x ≠ y ∧ ∃ e ∈ F, x ∈ e ∧ y ∈ e

noncomputable def compsS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : Finset (Finset (Fin v)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let alive := Finset.univ \ S
  let adj := fun x y : Fin v => x ∈ alive ∧ y ∈ alive ∧ x ≠ y ∧ ∃ e ∈ F, x ∈ e ∧ y ∈ e
  alive.image (fun x => alive.filter (fun y => Relation.ReflTransGen adj x y))

noncomputable def isoS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((compsS v F S).filter (fun T => T.card = 1)).card

noncomputable def oddS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((compsS v F S).filter (fun T => 3 ≤ T.card ∧ T.card % 2 = 1)).card

noncomputable def defectS (v : ℕ) (F : Finset (Finset (Fin v))) (d : ℕ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Finset (Fin v))).sup (fun S =>
    d * isoS v F S + (d % 2) * oddS v F S - d * S.card)

noncomputable def nuS (v : ℕ) (F : Finset (Finset (Fin v))) (d : ℕ) : ℕ := (d * v - defectS v F d) / 2

theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

section comps
variable {v : ℕ} {F : Finset (Finset (Fin v))} {S : Finset (Fin v)}

theorem adjS_symm {x y : Fin v} (h : adjS v F S x y) : adjS v F S y x := by
  obtain ⟨hx, hy, hne, e, he, hxe, hye⟩ := h
  exact ⟨hy, hx, fun h => hne h.symm, e, he, hye, hxe⟩

theorem R_symm {x y : Fin v} (h : Relation.ReflTransGen (adjS v F S) x y) :
    Relation.ReflTransGen (adjS v F S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adjS_symm hab) ih

theorem R_alive {x y : Fin v} (h : Relation.ReflTransGen (adjS v F S) x y) (hx : x ∉ S) :
    y ∉ S := by
  induction h with
  | refl => exact hx
  | tail _ hab _ => exact hab.2.1

theorem mem_compsS {T : Finset (Fin v)} : T ∈ compsS v F S ↔
    ∃ x, x ∉ S ∧ ∀ y, y ∈ T ↔ (y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y) := by
  classical
  unfold compsS
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Iff.rfl
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact (h y).symm

open Classical in
noncomputable def clsS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x : Fin v) :
    Finset (Fin v) :=
  Finset.univ.filter (fun y => y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y)

theorem mem_clsS {x y : Fin v} :
    y ∈ clsS v F S x ↔ y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y := by
  classical
  unfold clsS; simp

theorem clsS_mem {x : Fin v} (hx : x ∉ S) : clsS v F S x ∈ compsS v F S :=
  mem_compsS.mpr ⟨x, hx, fun _ => mem_clsS⟩

theorem self_mem_clsS {x : Fin v} (hx : x ∉ S) : x ∈ clsS v F S x :=
  mem_clsS.mpr ⟨hx, Relation.ReflTransGen.refl⟩

theorem eq_clsS {T : Finset (Fin v)} (hT : T ∈ compsS v F S) {y : Fin v} (hy : y ∈ T) :
    T = clsS v F S y := by
  obtain ⟨x, hx, h⟩ := mem_compsS.mp hT
  obtain ⟨_, hxy⟩ := (h y).mp hy
  ext z
  rw [h z, mem_clsS]
  constructor
  · rintro ⟨hz, hxz⟩; exact ⟨hz, (R_symm hxy).trans hxz⟩
  · rintro ⟨hz, hyz⟩; exact ⟨hz, hxy.trans hyz⟩

theorem mem_comps_alive {T : Finset (Fin v)} (hT : T ∈ compsS v F S) {y : Fin v} (hy : y ∈ T) :
    y ∉ S := by
  obtain ⟨x, _, h⟩ := mem_compsS.mp hT
  exact ((h y).mp hy).1

theorem comps_eq_of_mem {T T' : Finset (Fin v)} (hT : T ∈ compsS v F S) (hT' : T' ∈ compsS v F S)
    {y : Fin v} (hy : y ∈ T) (hy' : y ∈ T') : T = T' :=
  (eq_clsS hT hy).trans (eq_clsS hT' hy').symm

theorem clsS_eq_iff {x y : Fin v} (hx : x ∉ S) :
    clsS v F S x = clsS v F S y ↔ (y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y) := by
  constructor
  · intro h
    by_cases hy : y ∈ S
    · exfalso
      have := self_mem_clsS (F := F) hx
      rw [h, mem_clsS] at this
      exact R_alive (R_symm this.2) this.1 hy
    · have := self_mem_clsS (F := F) hy
      rw [← h, mem_clsS] at this
      exact this
  · rintro ⟨hy, hxy⟩
    exact eq_clsS (clsS_mem hx) (mem_clsS.mpr ⟨hy, hxy⟩)

theorem sum_comps (g : Fin v → ℕ) :
    ∑ y ∈ Finset.univ \ S, g y = ∑ T ∈ compsS v F S, ∑ y ∈ T, g y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ S) (t := compsS v F S)
    (g := clsS v F S) (fun y hy => clsS_mem (Finset.mem_sdiff.mp hy).2)]
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hy, rfl⟩; exact self_mem_clsS hy
  · intro hy; exact ⟨mem_comps_alive hT hy, (eq_clsS hT hy).symm⟩

def isolS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x : Fin v) : Prop :=
  x ∉ S ∧ ∀ y, ¬ adjS v F S x y

theorem R_of_isol {x y : Fin v} (hx : isolS v F S x) (h : Relation.ReflTransGen (adjS v F S) x y) :
    y = x := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, _⟩
  · exact h.symm
  · exact absurd hz (hx.2 z)

theorem clsS_isol {x : Fin v} (hx : isolS v F S x) : clsS v F S x = {x} := by
  ext y
  rw [mem_clsS, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩; exact R_of_isol hx h
  · rintro rfl; exact ⟨hx.1, Relation.ReflTransGen.refl⟩

theorem card_clsS_of_not_isol {x : Fin v} (hx : x ∉ S) (hni : ¬ isolS v F S x) :
    2 ≤ (clsS v F S x).card := by
  have : ∃ y, adjS v F S x y := by
    by_contra h
    push Not at h
    exact hni ⟨hx, h⟩
  obtain ⟨y, hy⟩ := this
  have h1 : x ∈ clsS v F S x := self_mem_clsS hx
  have h2 : y ∈ clsS v F S x := mem_clsS.mpr ⟨hy.2.1, Relation.ReflTransGen.single hy⟩
  have : ({x, y} : Finset (Fin v)) ⊆ clsS v F S x := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rw [Finset.card_pair hy.2.2.1] at this
  exact this

theorem card_one_iff {T : Finset (Fin v)} (hT : T ∈ compsS v F S) :
    T.card = 1 ↔ ∃ x, isolS v F S x ∧ T = {x} := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨x, ⟨mem_comps_alive hT (Finset.mem_singleton_self x), fun y hy => ?_⟩, rfl⟩
    have := eq_clsS hT (Finset.mem_singleton_self x)
    have hy' : y ∈ clsS v F S x := mem_clsS.mpr ⟨hy.2.1, Relation.ReflTransGen.single hy⟩
    rw [← this, Finset.mem_singleton] at hy'
    exact hy.2.2.1 hy'.symm
  · rintro ⟨x, _, rfl⟩; exact Finset.card_singleton x

open Classical in
theorem isoS_eq : isoS v F S = (Finset.univ.filter (fun x => isolS v F S x)).card := by
  unfold isoS
  symm
  apply Finset.card_bij (fun x _ => ({x} : Finset (Fin v)))
  · intro x hx
    have hx' : isolS v F S x := (Finset.mem_filter.mp hx).2
    have := clsS_isol hx'
    rw [mem_filter', ← this]
    exact ⟨clsS_mem hx'.1, by rw [this]; exact Finset.card_singleton x⟩
  · intro x _ y _ h
    exact Finset.singleton_injective h
  · intro T hT
    obtain ⟨hT, h1⟩ := mem_filter'.mp hT
    obtain ⟨x, hx, rfl⟩ := (card_one_iff hT).mp h1
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

end comps

open SimpleGraph

section TB
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def aug (H : SimpleGraph Y) (K : ℕ) : SimpleGraph (Y ⊕ Fin K) where
  Adj p q := p ≠ q ∧ ∀ a b, p = Sum.inl a → q = Sum.inl b → H.Adj a b
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun a b hp hq => (h2 b a hq hp).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem aug_case1 (H : SimpleGraph Y) (K : ℕ) (hpar : Even (Fintype.card Y + K))
    (u : Set (Y ⊕ Fin K)) (r : Fin K) (hr : Sum.inr r ∉ u) :
    ((⊤ : (aug H K).Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ u.ncard := by
  set G' := ((⊤ : (aug H K).Subgraph).deleteVerts u).coe
  let z0 : ((⊤ : (aug H K).Subgraph).deleteVerts u).verts := ⟨Sum.inr r, by simp [hr]⟩
  have hall : ∀ c : G'.ConnectedComponent, c = G'.connectedComponentMk z0 := by
    intro c
    induction c using ConnectedComponent.ind with
    | h z =>
      by_cases hz : z = z0
      · rw [hz]
      · apply ConnectedComponent.sound
        apply Adj.reachable
        rw [Subgraph.coe_adj]
        refine (Subgraph.deleteVerts_adj).mpr ⟨by simp, z.2.2, by simp, (by simpa using hr), ?_⟩
        rw [Subgraph.top_adj]
        exact ⟨fun h => hz (Subtype.ext h), fun a b _ hb => absurd hb Sum.inr_ne_inl⟩
  have hle : G'.oddComponents.ncard ≤ 1 := by
    calc G'.oddComponents.ncard ≤ ({G'.connectedComponentMk z0} : Set _).ncard := by
          apply Set.ncard_le_ncard
          · intro c _; simp [hall c]
          · exact Set.toFinite _
      _ = 1 := Set.ncard_singleton _
  by_cases hu : u.ncard = 0
  · have hu' : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).mp hu
    have hev : ¬ Odd G'.oddComponents.ncard := by
      rw [odd_ncard_oddComponents]
      subst hu'
      rw [Nat.not_odd_iff_even]
      have : Nat.card (((⊤ : (aug H K).Subgraph).deleteVerts (∅ : Set (Y ⊕ Fin K))).verts) =
          Fintype.card Y + K := by
        rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_empty, Nat.card_univ,
          Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
      rw [this]; exact hpar
    rw [hu]
    rcases Nat.lt_or_ge G'.oddComponents.ncard 1 with h | h
    · omega
    · exact absurd (by rw [show G'.oddComponents.ncard = 1 by omega]; exact odd_one) hev
  · omega

omit [DecidableEq Y] in
theorem aug_case2 (H : SimpleGraph Y) (K : ℕ)
    (u : Set (Y ⊕ Fin K)) (hr : ∀ r : Fin K, Sum.inr r ∈ u) :
    ((⊤ : (aug H K).Subgraph).deleteVerts u).coe.oddComponents.ncard =
      ((⊤ : H.Subgraph).deleteVerts (Sum.inl ⁻¹' u)).coe.oddComponents.ncard ∧
    u.ncard = (Sum.inl ⁻¹' u).ncard + K := by
  set U : Set Y := Sum.inl ⁻¹' u
  set G' := ((⊤ : (aug H K).Subgraph).deleteVerts u).coe
  set H' := ((⊤ : H.Subgraph).deleteVerts U).coe
  let f : ((⊤ : H.Subgraph).deleteVerts U).verts → ((⊤ : (aug H K).Subgraph).deleteVerts u).verts :=
    fun x => ⟨Sum.inl x.1, by
      have := x.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at this ⊢
      exact this⟩
  have fb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact Sum.inl_injective this
    · intro z
      rcases z with ⟨p, hp⟩
      have hp' : p ∉ u := by
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and] at hp
        exact hp
      cases p with
      | inl a =>
        refine ⟨⟨a, ?_⟩, rfl⟩
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and, U, Set.mem_preimage]
        exact hp'
      | inr r => exact absurd (hr r) hp'
  let φ : H' ≃g G' :=
    { toEquiv := Equiv.ofBijective f fb
      map_rel_iff' := by
        intro x y
        simp only [Equiv.ofBijective_apply, H', G', Subgraph.coe_adj, Subgraph.deleteVerts_adj,
          Subgraph.top_adj, Subgraph.verts_top, Set.mem_univ, true_and, f]
        constructor
        · rintro ⟨_, _, h⟩
          refine ⟨?_, ?_, h.2 _ _ rfl rfl⟩
          · have := x.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
              true_and] at this
            exact this
          · have := y.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
              true_and] at this
            exact this
        · rintro ⟨hx, hy, h⟩
          refine ⟨hx, hy, fun he => ?_, ?_⟩
          · exact h.ne (Sum.inl_injective he)
          · intro a b ha hb
            rw [Sum.inl_injective ha, Sum.inl_injective hb] at h
            exact h }
  constructor
  · let e := φ.connectedComponentEquiv
    have himg : G'.oddComponents = e '' H'.oddComponents := by
      ext c
      constructor
      · intro hc
        refine ⟨e.symm c, ?_, by simp⟩
        have h1 := Nat.card_coe_set_eq (e.symm c).supp
        have h2 := Nat.card_coe_set_eq (e (e.symm c)).supp
        have h3 := Nat.card_congr (ConnectedComponent.isoEquivSupp φ (e.symm c))
        simp only [Set.mem_ofPred_eq] at hc ⊢
        rw [← h1, h3, h2]
        simpa using hc
      · rintro ⟨c', hc', rfl⟩
        have h1 := Nat.card_coe_set_eq c'.supp
        have h2 := Nat.card_coe_set_eq (e c').supp
        have h3 := Nat.card_congr (ConnectedComponent.isoEquivSupp φ c')
        simp only [Set.mem_ofPred_eq] at hc' ⊢
        rw [← h2, ← h3, h1]
        exact hc'
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  · have hu : u = Sum.inl '' U ∪ Set.range Sum.inr := by
      ext p
      cases p with
      | inl a => simp [U]
      | inr r => simp [hr r]
    rw [hu, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨r, hr'⟩
      exact Sum.inr_ne_inl hr'

theorem aug_tutte (H : SimpleGraph Y) (K : ℕ) (hpar : Even (Fintype.card Y + K))
    (hH : ∀ U : Set Y, ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + K) :
    ∃ M : (aug H K).Subgraph, M.IsPerfectMatching := by
  rw [tutte]
  intro u hu
  unfold IsTutteViolator at hu
  by_cases h : ∃ r : Fin K, Sum.inr r ∉ u
  · obtain ⟨r, hr⟩ := h
    have := aug_case1 H K hpar u r hr
    omega
  · push Not at h
    obtain ⟨h1, h2⟩ := aug_case2 H K u h
    have := hH (Sum.inl ⁻¹' u)
    omega

theorem aug_extract (H : SimpleGraph Y) (K : ℕ) (M : (aug H K).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ (A : Finset Y) (π : Y → Y), (∀ a ∈ A, π a ∈ A ∧ π (π a) = a ∧ H.Adj a (π a)) ∧
      Fintype.card Y ≤ A.card + K := by
  classical
  have hex : ∀ x, ∃! y, M.Adj x y := fun x => hM.1 (hM.2 x)
  let p : Y ⊕ Fin K → Y ⊕ Fin K := fun x => (hex x).exists.choose
  have hp : ∀ x, M.Adj x (p x) := fun x => (hex x).exists.choose_spec
  have huniq : ∀ x y, M.Adj x y → y = p x := fun x y h => (hex x).unique h (hp x)
  let A : Finset Y := Finset.univ.filter (fun a => ∃ b, p (Sum.inl a) = Sum.inl b)
  let π : Y → Y := fun a => Sum.elim id (fun _ => a) (p (Sum.inl a))
  refine ⟨A, π, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hπ : π a = b := by simp only [π, hb, Sum.elim_inl, id]
    have hadj : M.Adj (Sum.inl a) (Sum.inl b) := hb ▸ hp _
    have hba : p (Sum.inl b) = Sum.inl a := (huniq _ _ hadj.symm).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hπ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hba⟩
    · rw [hπ]; simp only [π, hba, Sum.elim_inl, id]
    · rw [hπ]
      exact (M.adj_sub hadj).2 a b rfl rfl
  · have hc : (Finset.univ \ A).card ≤ K := by
      have : ∀ a ∈ Finset.univ \ A, ∃ r, p (Sum.inl a) = Sum.inr r := by
        intro a ha
        have hna : ¬ ∃ b, p (Sum.inl a) = Sum.inl b := by
          simpa [A] using ha
        cases hq : p (Sum.inl a) with
        | inl b => exact absurd ⟨b, hq⟩ hna
        | inr r => exact ⟨r, rfl⟩
      let g : Y → ℕ := fun a =>
        Sum.elim (fun _ => 0) (fun r : Fin K => r.val) (p (Sum.inl a))
      calc (Finset.univ \ A).card ≤ (Finset.range K).card := by
            apply Finset.card_le_card_of_injOn g
            · intro a ha
              obtain ⟨r, hr⟩ := this a ha
              simp only [Finset.coe_range, Set.mem_Iio, g, hr, Sum.elim_inr]
              exact r.2
            intro a ha a' ha' hg
            obtain ⟨r, hr⟩ := this a ha
            obtain ⟨r', hr'⟩ := this a' ha'
            have hgr : g a = r := by simp only [g, hr, Sum.elim_inr]
            have hgr' : g a' = r' := by simp only [g, hr', Sum.elim_inr]
            have hrr : r = r' := Fin.ext (hgr.symm.trans (hg.trans hgr'))
            have h1 : M.Adj (Sum.inr r) (Sum.inl a) := (hr ▸ hp (Sum.inl a)).symm
            have h2 : M.Adj (Sum.inr r) (Sum.inl a') := hrr ▸ (hr' ▸ hp (Sum.inl a')).symm
            have := (huniq _ _ h1).trans (huniq _ _ h2).symm
            exact Sum.inl_injective this
        _ = K := by simp
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ] at this
    omega

end TB

def blow (v d : ℕ) (F : Finset (Finset (Fin v))) : SimpleGraph (Fin v × Fin d) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ e ∈ F, a.1 ∈ e ∧ b.1 ∈ e
  symm := ⟨fun _ _ ⟨h1, e, he, ha, hb⟩ => ⟨fun h => h1 h.symm, e, he, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section blowT
open SimpleGraph
variable {v d : ℕ} {F : Finset (Finset (Fin v))}

theorem mem_dv {U : Set (Fin v × Fin d)} (z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) :
    z.val ∉ U := by
  have := z.2
  simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
    true_and] at this
  exact this

theorem dv_adj {U : Set (Fin v × Fin d)} (z z' : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Adj z z' ↔ (blow v d F).Adj z.val z'.val := by
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj]
  constructor
  · rintro ⟨_, _, _, _, h⟩; exact h
  · intro h; exact ⟨by simp, mem_dv z, by simp, mem_dv z', h⟩

theorem dv_proj {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U)
    {z z' : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts}
    (h : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Reachable z z') :
    Relation.ReflTransGen (adjS v F S) z.val.1 z'.val.1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rename_i a b _
    rw [dv_adj] at hab
    obtain ⟨hne, e, he, ha, hb⟩ := hab
    refine ih.tail ⟨fun hs => mem_dv a (hS _ hs a.val.2), fun hs => mem_dv b (hS _ hs b.val.2),
      hne, e, he, ha, hb⟩

theorem dv_reach {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U)
    {z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts}
    (hz : ¬ isolS v F S z.val.1) (hzS : z.val.1 ∉ S)
    {y : Fin v} (hy : Relation.ReflTransGen (adjS v F S) z.val.1 y) (j : Fin d)
    (hj : (y, j) ∉ U) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Reachable z
      ⟨(y, j), by simp [hj]⟩ := by
  have step : ∀ (x y : Fin v) (i j : Fin d) (hi : (x, i) ∉ U) (hj : (y, j) ∉ U),
      adjS v F S x y →
      ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Adj ⟨(x, i), by simp [hi]⟩
        ⟨(y, j), by simp [hj]⟩ := by
    intro x y i j hi hj h
    rw [dv_adj]
    exact ⟨h.2.2.1, h.2.2.2⟩
  induction hy generalizing j with
  | refl =>
    have : ∃ w, adjS v F S z.val.1 w := by
      by_contra h
      push Not at h
      exact hz ⟨hzS, h⟩
    obtain ⟨w, hw⟩ := this
    obtain ⟨k, hk⟩ := hS w hw.2.1
    have h1 := step z.val.1 w z.val.2 k (mem_dv z) hk hw
    have h2 := step w z.val.1 k j hk hj (adjS_symm hw)
    have hzz : (⟨(z.val.1, z.val.2), by simp [mem_dv z]⟩ :
        ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) = z := rfl
    rw [hzz] at h1
    exact h1.reachable.trans h2.reachable
  | tail _ hab ih =>
    rename_i b c _
    obtain ⟨k, hk⟩ := hS b hab.1
    exact (ih k hk).trans (step b c k j hk hj hab).reachable

theorem dv_supp {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS1 : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U) (hS2 : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U)
    (c : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.ConnectedComponent)
    (z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts)
    (hzc : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.connectedComponentMk z = c)
    (hz : ¬ isolS v F S z.val.1)
    (hT : ∀ x ∈ clsS v F S z.val.1, ∀ i, (x, i) ∉ U) :
    c.supp.ncard = (clsS v F S z.val.1).card * d := by
  classical
  have hzS : z.val.1 ∉ S := fun h => mem_dv z (hS1 _ h z.val.2)
  have hsupp : c.supp = {w | w.val.1 ∈ clsS v F S z.val.1} := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq, mem_clsS]
    rw [← hzc, ConnectedComponent.eq]
    constructor
    · intro h
      exact ⟨fun hs => mem_dv w (hS1 _ hs w.val.2), dv_proj hS1 h.symm⟩
    · rintro ⟨_, h⟩
      exact (dv_reach hS2 hz hzS h w.val.2 (mem_dv w)).symm
  rw [hsupp]
  have himg : Subtype.val '' {w : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts |
      w.val.1 ∈ clsS v F S z.val.1} = ↑(clsS v F S z.val.1 ×ˢ (Finset.univ : Finset (Fin d))) := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_product, Finset.coe_univ,
      Set.mem_prod, Set.mem_univ, and_true, Finset.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hp
      exact ⟨⟨p, by simpa using hT p.1 hp p.2⟩, hp, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem blow_tutte (K : ℕ) (hK : defectS v F d ≤ K) (U : Set (Fin v × Fin d)) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + K := by
  classical
  set Gd := ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe
  let S : Finset (Fin v) := Finset.univ.filter (fun x => ∀ i, (x, i) ∈ U)
  have hS1 : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U := fun x hx => (Finset.mem_filter.mp hx).2
  have hS2 : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U := by
    intro x hx
    by_contra h
    push Not at h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let rep : Gd.ConnectedComponent → ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts :=
    fun c => c.exists_rep.choose
  have hrep : ∀ c, Gd.connectedComponentMk (rep c) = c := fun c => c.exists_rep.choose_spec
  have hrepS : ∀ c, (rep c).val.1 ∉ S := fun c h => mem_dv (rep c) (hS1 _ h (rep c).val.2)
  let P1 : Finset (Fin v × Fin d) := Finset.univ.filter (fun p => p ∉ U ∧ isolS v F S p.1)
  let N1 : Finset (Fin v) := Finset.univ.filter (fun x => x ∉ S ∧ ¬ isolS v F S x ∧ ∃ i, (x, i) ∈ U)
  let Q1 : Finset (Finset (Fin v)) := (compsS v F S).filter
    (fun T => 2 ≤ T.card ∧ ∃ x ∈ T, ∃ i, (x, i) ∈ U)
  let Q2 : Finset (Finset (Fin v)) := (compsS v F S).filter
    (fun T => 2 ≤ T.card ∧ d % 2 = 1 ∧ T.card % 2 = 1)

  have hsplit : Gd.oddComponents ⊆ {c | c ∈ Gd.oddComponents ∧ isolS v F S (rep c).val.1} ∪
      {c | c ∈ Gd.oddComponents ∧ ¬ isolS v F S (rep c).val.1} := by
    intro c hc
    by_cases h : isolS v F S (rep c).val.1
    · exact Or.inl ⟨hc, h⟩
    · exact Or.inr ⟨hc, h⟩
  have hO1 : {c | c ∈ Gd.oddComponents ∧ isolS v F S (rep c).val.1}.ncard ≤ P1.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => (rep c).val)
    · rintro c ⟨_, hc⟩
      simp only [P1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨mem_dv _, hc⟩
    · intro c _ c' _ h
      have : rep c = rep c' := Subtype.ext h
      rw [← hrep c, ← hrep c', this]
  have hO2 : {c | c ∈ Gd.oddComponents ∧ ¬ isolS v F S (rep c).val.1}.ncard ≤ (Q1 ∪ Q2).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => clsS v F S (rep c).val.1)
    · rintro c ⟨hodd, hc⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Q1, Q2, Finset.mem_filter]
      have hmem := clsS_mem (F := F) (hrepS c)
      have h2 := card_clsS_of_not_isol (hrepS c) hc
      by_cases hp : ∃ x ∈ clsS v F S (rep c).val.1, ∃ i, (x, i) ∈ U
      · exact Or.inl ⟨hmem, h2, hp⟩
      · push Not at hp
        have hn := dv_supp hS1 hS2 c (rep c) (hrep c) hc hp
        have hodd' : Odd c.supp.ncard := hodd
        rw [hn, Nat.odd_mul] at hodd'
        exact Or.inr ⟨hmem, h2, Nat.odd_iff.mp hodd'.2, Nat.odd_iff.mp hodd'.1⟩
    · rintro c ⟨_, hc⟩ c' _ h
      simp only at h
      obtain ⟨_, hR⟩ := (clsS_eq_iff (hrepS c)).mp h
      have := dv_reach hS2 hc (hrepS c) hR (rep c').val.2 (mem_dv _)
      rw [← hrep c, ← hrep c']
      exact ConnectedComponent.sound this
  have hQ1 : Q1.card ≤ N1.card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun T x => x ∈ T)
    · intro T hT
      obtain ⟨hT, h2, x, hx, i, hi⟩ := Finset.mem_filter.mp hT
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_comps_alive hT hx, ?_, i, hi⟩, hx⟩
      intro hiso
      have := eq_clsS hT hx
      rw [clsS_isol hiso] at this
      rw [this, Finset.card_singleton] at h2
      omega
    · intro x _ T hT T' hT'
      exact comps_eq_of_mem (Finset.mem_filter.mp hT.1).1 (Finset.mem_filter.mp hT'.1).1 hT.2 hT'.2
  have hQ2 : Q2.card ≤ (d % 2) * oddS v F S := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have : Q2 = ∅ := by
        apply Finset.filter_false_of_mem
        intro T _ hT
        omega
      rw [this, h]; simp
    · rw [h, one_mul]
      unfold oddS
      apply Finset.card_le_card
      intro T hT
      obtain ⟨hT, h2, _, ho⟩ := Finset.mem_filter.mp hT
      refine mem_filter'.mpr ⟨hT, ?_, ho⟩
      omega
  have hcount : P1.card + N1.card + d * S.card ≤ d * isoS v F S + U.ncard := by
    have e1 : U.ncard = ∑ x : Fin v, ∑ i : Fin d, if (x, i) ∈ U then 1 else 0 := by
      rw [Set.ncard_eq_toFinset_card', ← Fintype.sum_prod_type', ← Finset.card_filter]
      congr 1; ext p; simp
    have e2 : P1.card = ∑ x : Fin v, ∑ i : Fin d, if ((x, i) ∉ U ∧ isolS v F S x) then 1 else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.card_filter]
    have e3 : N1.card = ∑ x : Fin v,
        if (x ∉ S ∧ ¬ isolS v F S x ∧ ∃ i, (x, i) ∈ U) then 1 else 0 := by
      rw [← Finset.card_filter]
    have e4 : S.card = ∑ x : Fin v, if x ∈ S then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext x; simp
    have e5 : isoS v F S = ∑ x : Fin v, if isolS v F S x then 1 else 0 := by
      rw [isoS_eq, ← Finset.card_filter]
    rw [e1, e2, e3, e4, e5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hsplit : (∑ i : Fin d, if (x, i) ∉ U then 1 else 0) +
        (∑ i : Fin d, if (x, i) ∈ U then 1 else 0) = d := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin d, ((if (x, i) ∉ U then 1 else 0) + (if (x, i) ∈ U then 1 else 0) : ℕ) = 1 := by
        intro i; by_cases h : (x, i) ∈ U <;> simp [h]
      rw [Finset.sum_congr rfl (fun i _ => this i)]; simp
    by_cases hiso : isolS v F S x
    · have hxS : x ∉ S := hiso.1
      simp only [hiso, and_true, hxS, not_true_eq_false, false_and, and_false, ite_false,
        ite_true, mul_zero, mul_one, add_zero, not_false_eq_true, true_and]
      omega
    · simp only [hiso, and_false, ite_false, Finset.sum_const_zero, zero_add, mul_zero,
        not_false_eq_true, true_and]
      by_cases hxS : x ∈ S
      · have hall := hS1 x hxS
        simp only [hxS, not_true_eq_false, false_and, ite_false, ite_true, mul_one, zero_add, hall,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      · simp only [hxS, not_false_eq_true, true_and, ite_false, mul_zero, add_zero]
        split_ifs with hex
        · obtain ⟨i, hi⟩ := hex
          have := Finset.single_le_sum (f := fun i : Fin d => if (x, i) ∈ U then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [hi, ite_true] at this
          exact this
        · exact Nat.zero_le _
  have hdef : d * isoS v F S + (d % 2) * oddS v F S - d * S.card ≤ K := by
    refine le_trans ?_ hK
    unfold defectS
    exact Finset.le_sup (f := fun S => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
      (Finset.mem_univ S)
  have h1 := (Set.ncard_le_ncard hsplit).trans (Set.ncard_union_le _ _)
  have h2 := Finset.card_union_le Q1 Q2
  omega

end blowT

def degM {v : ℕ} (F : Finset (Finset (Fin v))) (m : Finset (Fin v) → ℕ) (u : Fin v) : ℕ :=
  ∑ e ∈ F, if u ∈ e then m e else 0

theorem pair_eq_of_card {v : ℕ} {e : Finset (Fin v)} (he : e.card = 2) {x y : Fin v}
    (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) : ({x, y} : Finset (Fin v)) = e := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [he, Finset.card_pair hxy]

theorem exists_dmatch {v d : ℕ} (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) :
    ∃ M : Finset (Fin v) → ℕ, (∀ u, degM F M u ≤ d) ∧ nuS v F d ≤ F.sum M := by
  classical
  set N := d * v with hN
  set K := defectS v F d + (N + defectS v F d) % 2 with hK
  have hpar : Even (Fintype.card (Fin v × Fin d) + K) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.even_iff, mul_comm, ← hN]
    omega
  obtain ⟨Mt, hMt⟩ := aug_tutte (blow v d F) K hpar (blow_tutte K (by omega))
  obtain ⟨A, π, hA, hcard⟩ := aug_extract (blow v d F) K Mt hMt
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, ← hN] at hcard
  have hne : ∀ a ∈ A, a.1 ≠ (π a).1 := fun a ha => (hA a ha).2.2.1
  have hinF : ∀ a ∈ A, ({a.1, (π a).1} : Finset (Fin v)) ∈ F := by
    intro a ha
    obtain ⟨hne, e, he, h1, h2⟩ := (hA a ha).2.2
    rw [pair_eq_of_card (hF e he) hne h1 h2]; exact he
  let A' := A.filter (fun a => a.1 < (π a).1)
  let f : Fin v × Fin d → Finset (Fin v) := fun a => {a.1, (π a).1}
  let M : Finset (Fin v) → ℕ := fun e => (A'.filter (fun a => f a = e)).card
  refine ⟨M, ?_, ?_⟩
  · intro u
    have hdeg : degM F M u = (A'.filter (fun a => u ∈ f a)).card := by
      unfold degM
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F)]
      · apply Finset.sum_congr rfl
        intro e _
        split_ifs with hu
        · simp only [M]; congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, rfl⟩; exact ⟨⟨ha, hu⟩, rfl⟩
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
        · symm; rw [Finset.card_eq_zero]; ext a
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨_, hua⟩ rfl; exact hu hua
      · intro a ha
        exact hinF a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    rw [hdeg]
    calc (A'.filter (fun a => u ∈ f a)).card ≤ (Finset.univ : Finset (Fin d)).card := by
          apply Finset.card_le_card_of_injOn (fun a => if a.1 = u then a.2 else (π a).2)
          · intro _ _; simp
          · intro a ha a' ha' h
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, A', f,
              Finset.mem_insert, Finset.mem_singleton] at ha ha'
            obtain ⟨⟨haA, hlt⟩, hua⟩ := ha
            obtain ⟨⟨haA', hlt'⟩, hua'⟩ := ha'
            have pa := hA a haA
            have pa' := hA a' haA'
            simp only at h
            split_ifs at h with h1 h2 h2
            · exact Prod.ext (h1.trans h2.symm) h
            · exfalso
              have hu' : (π a').1 = u := by rcases hua' with h | h; exact absurd h.symm h2; exact h.symm
              have : a = π a' := Prod.ext (h1.trans hu'.symm) h
              rw [this, pa'.2.1] at hlt
              rw [this] at h1
              omega
            · exfalso
              have hu : (π a).1 = u := by rcases hua with h | h; exact absurd h.symm h1; exact h.symm
              have : π a = a' := Prod.ext (hu.trans h2.symm) h
              rw [← this, pa.2.1] at hlt'
              rw [← this] at h2
              omega
            · have hu : (π a).1 = u := by rcases hua with h | h; exact absurd h.symm h1; exact h.symm
              have hu' : (π a').1 = u := by rcases hua' with h | h; exact absurd h.symm h2; exact h.symm
              have : π a = π a' := Prod.ext (hu.trans hu'.symm) h
              have := congrArg π this
              rwa [pa.2.1, pa'.2.1] at this
      _ = d := by simp
  · have hsum : F.sum M = A'.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F)]
      intro a ha
      exact hinF a (Finset.mem_filter.mp ha).1
    let A'' := A.filter (fun a => (π a).1 < a.1)
    have hc2 : A''.card = A'.card := by
      apply Finset.card_nbij' π π
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A'', A'] at ha ⊢
        obtain ⟨haA, hlt⟩ := ha
        rw [(hA a haA).2.1]
        exact ⟨(hA a haA).1, hlt⟩
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A'', A'] at ha ⊢
        obtain ⟨haA, hlt⟩ := ha
        rw [(hA a haA).2.1]
        exact ⟨(hA a haA).1, hlt⟩
      · intro a ha
        exact (hA a (Finset.mem_filter.mp ha).1).2.1
      · intro a ha
        exact (hA a (Finset.mem_filter.mp ha).1).2.1
    have hunion : A'.card + A''.card = A.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter, A', A'']
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (hne a h)) with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
      · rw [Finset.disjoint_left]
        intro a h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    unfold nuS
    rw [← hN, hsum]
    omega

def valM {v : ℕ} (F : Finset (Finset (Fin v))) (d : ℕ) (m : Finset (Fin v) → ℕ) : ℕ :=
  ∑ u, min (degM F m u) d

section valsec
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem sum_degM (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) :
    ∑ u, degM F m u = 2 * F.sum m := by
  unfold degM
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hF e he]

theorem valM_le_two (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ 2 * F.sum m := by
  rw [← sum_degM hF]
  exact Finset.sum_le_sum (fun u _ => min_le_left _ _)

theorem degM_isol (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) {u : Fin v}
    (hu : isolS v F ∅ u) : degM F m u = 0 := by
  unfold degM
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hue
  · exfalso
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by rw [hF e he]; norm_num) u
    exact hu.2 y ⟨Finset.notMem_empty u, Finset.notMem_empty y, hne.symm, e, he, hue, hy⟩
  · rfl

theorem exists_edge_of_not_isol {u : Fin v} (hu : ¬ isolS v F ∅ u) : ∃ e ∈ F, u ∈ e := by
  by_contra h
  push Not at h
  exact hu ⟨Finset.notMem_empty u, fun y hy => h _ hy.2.2.2.choose_spec.1 hy.2.2.2.choose_spec.2.1⟩

open Classical in
theorem card_nonisol :
    (∑ u : Fin v, if isolS v F ∅ u then 0 else 1) = v - isoS v F ∅ := by
  classical
  rw [isoS_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
    (p := fun x => isolS v F ∅ x)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [show (∑ u : Fin v, if isolS v F ∅ u then 0 else 1) =
      (Finset.univ.filter (fun x => ¬ isolS v F ∅ x)).card by
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp_all]
  omega

open Classical in
theorem valM_le_iso (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ d * (v - isoS v F ∅) := by
  rw [← card_nonisol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with h
  · rw [degM_isol hF m h]; simp
  · simp

open Classical in
theorem le_valM_of_sat (d : ℕ) (m : Finset (Fin v) → ℕ)
    (h : ∀ u, ¬ isolS v F ∅ u → d ≤ degM F m u) :
    d * (v - isoS v F ∅) ≤ valM F d m := by
  rw [← card_nonisol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with hu
  · simp
  · simpa using h u hu

theorem degM_update (m : Finset (Fin v) → ℕ) {e : Finset (Fin v)} (he : e ∈ F) (w : Fin v) :
    degM F (Function.update m e (m e + 1)) w = degM F m w + if w ∈ e then 1 else 0 := by
  classical
  unfold degM
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he]
  have : ∑ x ∈ F.erase e, (if w ∈ x then Function.update m e (m e + 1) x else 0) =
      ∑ x ∈ F.erase e, (if w ∈ x then m x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self]
  split_ifs <;> omega

theorem sum_update (m : Finset (Fin v) → ℕ) {e : Finset (Fin v)} (he : e ∈ F) :
    F.sum (Function.update m e (m e + 1)) = F.sum m + 1 := by
  classical
  rw [← Finset.add_sum_erase F _ he, ← Finset.add_sum_erase F m he]
  have : ∑ x ∈ F.erase e, Function.update m e (m e + 1) x = ∑ x ∈ F.erase e, m x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  omega

theorem exists_sub_sum {α : Type*} [DecidableEq α] (s : Finset α) (M : α → ℕ) (t : ℕ)
    (ht : t ≤ s.sum M) : ∃ m : α → ℕ, (∀ a, m a ≤ M a) ∧ s.sum m = t := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at ht ⊢; omega⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at ht
    by_cases h : t ≤ ∑ x ∈ s, M x
    · obtain ⟨m, hm, hs⟩ := ih t h
      refine ⟨Function.update m a 0, fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simp
        · rw [Function.update_of_ne hb]; exact hm b
      · rw [Finset.sum_insert ha, Function.update_self, zero_add]
        rw [← hs]
        apply Finset.sum_congr rfl
        intro b hb
        rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hb))]
    · refine ⟨Function.update M a (t - ∑ x ∈ s, M x), fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne hb]
      · rw [Finset.sum_insert ha, Function.update_self]
        have : ∑ x ∈ s, Function.update M a (t - ∑ x ∈ s, M x) x = ∑ x ∈ s, M x := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hb))]
        rw [this]; omega

theorem degM_mono {m m' : Finset (Fin v) → ℕ} (h : ∀ e, m e ≤ m' e) (u : Fin v) :
    degM F m u ≤ degM F m' u := by
  unfold degM
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact h e
  · rfl

theorem valM_of_dmatch (hF : ∀ e ∈ F, e.card = 2) {d : ℕ} {m : Finset (Fin v) → ℕ}
    (h : ∀ u, degM F m u ≤ d) : valM F d m = 2 * F.sum m := by
  rw [← sum_degM hF]
  unfold valM
  apply Finset.sum_congr rfl
  intro u _
  exact min_eq_left (h u)

theorem cover_lower (hF : ∀ e ∈ F, e.card = 2) (d t : ℕ) (hne : 0 < t → F.Nonempty) :
    ∃ m : Finset (Fin v) → ℕ, F.sum m = t ∧
      min (2 * t) (min (t + nuS v F d) (d * (v - isoS v F ∅))) ≤ valM F d m := by
  classical
  obtain ⟨M, hMd, hMnu⟩ := exists_dmatch (d := d) F hF
  by_cases ht : t ≤ F.sum M
  · obtain ⟨m, hm, hs⟩ := exists_sub_sum F M t ht
    refine ⟨m, hs, ?_⟩
    rw [valM_of_dmatch hF (fun u => (degM_mono hm u).trans (hMd u)), hs]
    exact min_le_left _ _
  · push Not at ht
    have key : ∀ j, ∃ m : Finset (Fin v) → ℕ, F.sum m = F.sum M + j ∧
        min (2 * F.sum M + j) (d * (v - isoS v F ∅)) ≤ valM F d m := by
      intro j
      induction j with
      | zero =>
        refine ⟨M, by simp, ?_⟩
        rw [valM_of_dmatch hF hMd]
        exact min_le_left _ _
      | succ j ih =>
        obtain ⟨m, hs, hv⟩ := ih
        obtain ⟨e0, he0⟩ := hne (by omega)
        by_cases hsat : d * (v - isoS v F ∅) ≤ valM F d m
        · refine ⟨Function.update m e0 (m e0 + 1), by rw [sum_update m he0, hs]; ring, ?_⟩
          refine (min_le_right _ _).trans (hsat.trans ?_)
          unfold valM
          apply Finset.sum_le_sum
          intro u _
          rw [degM_update m he0]
          omega
        · have : ∃ u, ¬ isolS v F ∅ u ∧ degM F m u < d := by
            by_contra hc
            push Not at hc
            exact hsat (le_valM_of_sat d m hc)
          obtain ⟨u, hu, hdu⟩ := this
          obtain ⟨e, he, hue⟩ := exists_edge_of_not_isol hu
          refine ⟨Function.update m e (m e + 1), by rw [sum_update m he, hs]; ring, ?_⟩
          have hinc : valM F d m + 1 ≤ valM F d (Function.update m e (m e + 1)) := by
            unfold valM
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ (fun w => min (degM F (Function.update m e (m e + 1)) w) d)
                (Finset.mem_univ u)]
            have h1 : min (degM F m u) d + 1 ≤
                min (degM F (Function.update m e (m e + 1)) u) d := by
              rw [degM_update m he]; simp only [hue, ↓reduceIte]; omega
            have h2 : ∑ x ∈ Finset.univ.erase u, min (degM F m x) d ≤
                ∑ x ∈ Finset.univ.erase u, min (degM F (Function.update m e (m e + 1)) x) d := by
              apply Finset.sum_le_sum
              intro w _
              rw [degM_update m he]
              omega
            omega
          omega
    obtain ⟨m, hs, hv⟩ := key (t - F.sum M)
    refine ⟨m, by rw [hs]; omega, ?_⟩
    refine le_trans ?_ hv
    have : t + nuS v F d ≤ 2 * F.sum M + (t - F.sum M) := by omega
    exact (min_le_right _ _).trans (min_le_min_right _ this)

end valsec

section weak
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem comp_bound (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ)
    (S T : Finset (Fin v)) :
    2 * (∑ u ∈ T, min (degM F m u) d) + (if T.card = 1 then d else 0) +
      (if 3 ≤ T.card ∧ T.card % 2 = 1 then d % 2 else 0) ≤
    2 * (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) + d * T.card := by
  classical
  set E := ∑ e ∈ F, if (T.filter (· ∈ e)).card = 2 then m e else 0
  set X := ∑ e ∈ F, if (T.filter (· ∈ e)).card = 1 then m e else 0
  have hc2 : ∀ e ∈ F, (T.filter (· ∈ e)).card ≤ 2 := by
    intro e he
    rw [← hF e he]
    apply Finset.card_le_card
    intro x hx; exact (Finset.mem_filter.mp hx).2
  have hdeg : ∑ u ∈ T, degM F m u = 2 * E + X := by
    unfold degM
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have := hc2 e he
    interval_cases h : (T.filter (· ∈ e)).card <;> simp
  have hy : (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) = E + X := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have := hc2 e he
    interval_cases h : (T.filter (· ∈ e)).card <;> simp
  rw [hy]
  have hf1 : ∑ u ∈ T, min (degM F m u) d ≤ 2 * E + X := by
    rw [← hdeg]; exact Finset.sum_le_sum (fun u _ => min_le_left _ _)
  have hf2 : ∑ u ∈ T, min (degM F m u) d ≤ d * T.card := by
    calc ∑ u ∈ T, min (degM F m u) d ≤ ∑ u ∈ T, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  split_ifs with h1 h2 h2
  · omega
  · have hE : E = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have : (T.filter (· ∈ e)).card ≤ 1 := h1 ▸ Finset.card_le_card (Finset.filter_subset _ _)
      simp only [show ¬ ((T.filter (· ∈ e)).card = 2) by omega, ↓reduceIte]
    have : d * T.card = d := by rw [h1, mul_one]
    omega
  · rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · omega
    · have hP : d * T.card % 2 = 1 := by rw [Nat.mul_mod, hd, h2.2]
      set P := d * T.card
      omega
  · omega

theorem weak_main (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ)
    (S : Finset (Fin v)) :
    2 * valM F d m + d * isoS v F S + (d % 2) * oddS v F S ≤
      2 * F.sum m + d * v + d * S.card := by
  classical

  have hmeet : ∑ T ∈ compsS v F S, (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) ≤
      F.sum m := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e he
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : ((compsS v F S).filter (fun T => 0 < (T.filter (· ∈ e)).card)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro T hT T' hT'
      obtain ⟨hT, hx⟩ := Finset.mem_filter.mp hT
      obtain ⟨hT', hy⟩ := Finset.mem_filter.mp hT'
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hx
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hy
      rw [Finset.mem_filter] at hx hy
      by_cases hxy : x = y
      · subst hxy; exact comps_eq_of_mem hT hT' hx.1 hy.1
      · have hxS := mem_comps_alive hT hx.1
        have hyS := mem_comps_alive hT' hy.1
        have hyT : y ∈ T := by
          rw [eq_clsS hT hx.1, mem_clsS]
          exact ⟨hyS, Relation.ReflTransGen.single ⟨hxS, hyS, hxy, e, he, hx.2, hy.2⟩⟩
        exact comps_eq_of_mem hT hT' hyT hy.1
    calc _ ≤ 1 * m e := Nat.mul_le_mul_right _ this
      _ = m e := one_mul _
  have hiso : d * isoS v F S = ∑ T ∈ compsS v F S, if T.card = 1 then d else 0 := by
    unfold isoS
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp_all
  have hodd : (d % 2) * oddS v F S =
      ∑ T ∈ compsS v F S, if 3 ≤ T.card ∧ T.card % 2 = 1 then d % 2 else 0 := by
    unfold oddS
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp_all
  have hcard : ∑ T ∈ compsS v F S, d * T.card = d * (v - S.card) := by
    rw [← Finset.mul_sum]
    congr 1
    have := sum_comps (F := F) (S := S) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [← this, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  have hval : valM F d m ≤ d * S.card + ∑ T ∈ compsS v F S, ∑ u ∈ T, min (degM F m u) d := by
    unfold valM
    rw [← Finset.sum_sdiff (Finset.subset_univ S), sum_comps, add_comm]
    apply Nat.add_le_add_right
    calc ∑ u ∈ S, min (degM F m u) d ≤ ∑ u ∈ S, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomp : 2 * (∑ T ∈ compsS v F S, ∑ u ∈ T, min (degM F m u) d) + d * isoS v F S +
      (d % 2) * oddS v F S ≤
      2 * (∑ T ∈ compsS v F S, (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0)) +
      d * (v - S.card) := by
    rw [hiso, hodd, ← hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun T _ => comp_bound hF d m S T)
  have hSv : S.card ≤ v := by
    have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
  have : d * (v - S.card) + d * S.card = d * v := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hSv]
  omega

theorem cover_upper (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ F.sum m + nuS v F d := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin v)))
    Finset.univ_nonempty (fun S => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
  have hdef : defectS v F d = d * isoS v F S + (d % 2) * oddS v F S - d * S.card := by
    unfold defectS; exact hS
  have hw := weak_main hF d m S
  have h2 := valM_le_two hF d m
  have hdv : valM F d m ≤ d * v := by
    unfold valM
    calc ∑ u, min (degM F m u) d ≤ ∑ _u : Fin v, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * v := by simp [mul_comm]
  unfold nuS
  rw [hdef]
  set N := d * v
  omega

end weak

theorem mem_union' {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @max (Finset α) (@Finset.instMax α inst) s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

theorem mem_insert' {α : Type*} {inst : DecidableEq α} {s : Finset α} {a b : α} :
    a ∈ @Insert.insert _ _ (@Finset.instInsert α inst) b s ↔ a = b ∨ a ∈ s := Finset.mem_insert

theorem mem_image' {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem mem_sdiff' {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @SDiff.sdiff _ (@Finset.instSDiff α inst) s t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

noncomputable def keepsS (n : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p

noncomputable def validS (n : ℕ) (D : ℕ) (w : Finset (Fin n) → ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
      keepsS n (Finset.univ.filter (fun x => lost x < w x))

theorem inner_congr {n : ℕ} (L L' : List (Finset (Fin n) → Bool)) (hL : L = L')
    (X X' : Finset (Finset (Fin n) → Bool)) (hX : ∀ f, f ∈ X ↔ f ∈ X')
    (A A' : Finset (Finset (Fin n))) (hA : ∀ u, u ∈ A ↔ u ∈ A') (Q Q' : Prop) (hQ : Q ↔ Q')
    (p : ℕ) :
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ X, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔ Q) ↔
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L'.length C ∧
      C.output < L'.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ X', ∃ j < L'.length+C.size,
        ∀ x ∈ A', (C.wires (L'.map (fun g => g x))).getD j false = f x) ↔ Q') := by
  subst hL
  simp only [hX, hA, hQ]

theorem dec_mem_c {n : ℕ} (a : Fin n) (x : Finset (Fin n)) :
    @decide (a ∈ x) (Classical.propDecidable _) = decide (a ∈ x) := by
  by_cases h : a ∈ x <;> simp [h]

theorem bit_fun_eq {n : ℕ} (a : Fin n) {dec : ∀ x : Finset (Fin n), Decidable (a ∈ x)} :
    (fun x : Finset (Fin n) => @decide (a ∈ x) (dec x)) = (fun u => decide (a ∈ u)) := by
  funext x; by_cases h : a ∈ x <;> simp [h]

theorem neg_fun_eq {n : ℕ} (a : Fin n) {dec : ∀ x : Finset (Fin n), Decidable (a ∈ x)} :
    (fun x : Finset (Fin n) => !(@decide (a ∈ x) (dec x))) = (fun u => decide (a ∉ u)) := by
  funext x; by_cases h : a ∈ x <;> simp [h]

theorem pair_le {n : ℕ} (w : Finset (Fin n) → ℕ) (j : Fin n) (P : Finset (Fin n) → Prop)
    [DecidablePred P] (hP : ∀ u, j ∉ u → P u ∨ P (insert j u)) :
    ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u)) ≤
      ∑ x ∈ (Finset.univ.filter (fun u => 0 < w u)).filter P, w x := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun u => if P u then u else insert j u
  have hφP : ∀ u, j ∉ u → P (φ u) := by
    intro u hu
    by_cases h : P u
    · simp only [φ, h, ↓reduceIte]
    · simp only [φ, h, ↓reduceIte]; exact (hP u hu).resolve_left h
  have hφinj : Set.InjOn φ ((Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro u hu u' hu' h
    have hu : j ∉ u := (Finset.mem_filter.mp hu).2
    have hu' : j ∉ u' := (Finset.mem_filter.mp hu').2
    have key : ∀ x, j ∉ x → (φ x).erase j = x := by
      intro x hx
      by_cases h : P x
      · simp only [φ, h, ↓reduceIte]; exact Finset.erase_eq_of_notMem hx
      · simp only [φ, h, ↓reduceIte]; exact Finset.erase_insert hx
    rw [← key u hu, ← key u' hu', h]
  calc ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u))
      ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), w (φ u) := by
        apply Finset.sum_le_sum
        intro u _
        by_cases h : P u
        · simp only [φ, h, ↓reduceIte]; exact min_le_left _ _
        · simp only [φ, h, ↓reduceIte]; exact min_le_right _ _
    _ = ∑ x ∈ (Finset.univ.filter (fun u => j ∉ u)).image φ, w x := (Finset.sum_image hφinj).symm
    _ ≤ ∑ x ∈ Finset.univ.filter P, w x := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφP u (Finset.mem_filter.mp hu).2⟩
    _ = ∑ x ∈ (Finset.univ.filter (fun u => 0 < w u)).filter P, w x := by
        apply (Finset.sum_subset _ _).symm
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x hx hx'
          by_contra hw
          exact hx' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.pos_of_ne_zero hw⟩, (Finset.mem_filter.mp hx).2⟩)

theorem split_sum {n : ℕ} (j b : Fin n) (hjb : j ≠ b) (G : Finset (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), G u =
      ∑ u ∈ Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u), G u +
      ∑ u ∈ Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u), G (insert b u) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => b ∉ u)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u; simp
  · rw [← Finset.sum_image (f := G) (g := insert b)]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image]
      constructor
      · rintro ⟨hj, hb⟩
        refine ⟨u.erase b, ⟨?_, Finset.notMem_erase b u⟩, Finset.insert_erase hb⟩
        intro h; exact hj (Finset.mem_of_mem_erase h)
      · rintro ⟨x, ⟨hj, _⟩, rfl⟩
        refine ⟨?_, Finset.mem_insert_self b x⟩
        rw [Finset.mem_insert]; push Not; exact ⟨hjb, hj⟩
    · intro x hx y hy h
      have hx : b ∉ x := (Finset.mem_filter.mp hx).2.2
      have hy : b ∉ y := (Finset.mem_filter.mp hy).2.2
      rw [← Finset.erase_insert hx, ← Finset.erase_insert hy]
      exact congrArg (fun z => Finset.erase z b) h

theorem flip_crit {n : ℕ} (b : Fin n) (K D : ℕ) (w : Finset (Fin n) → ℕ)
    (hw : ∀ u, b ∉ u → w u + w (insert b u) = K) :
    (∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u))) ↔
      D ≤ ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), min (w u) (w (insert b u)) := by
  constructor
  · intro h; exact h b
  · intro h j
    by_cases hjb : j = b
    · subst hjb; exact h
    refine h.trans ?_
    rw [split_sum j b hjb, split_sum b j (Ne.symm hjb), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hZ : Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u ∧ j ∉ u) =
        Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u) := by
      ext u; simp [and_comm]
    rw [hZ]
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨hj, hb⟩ := (Finset.mem_filter.mp hu).2
    have h1 := hw u hb
    have h2 := hw (insert j u) (by rw [Finset.mem_insert]; push Not; exact ⟨Ne.symm hjb, hb⟩)
    rw [show insert j (insert b u) = insert b (insert j u) from Finset.insert_comm _ _ _]
    omega

noncomputable def blockS (n : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (s : Finset (Fin (2^(n-1)))) : Finset (Finset (Fin n)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let lo := fun i : Fin (2^(n-1)) => (row i).val
  let hi := fun i : Fin (2^(n-1)) => insert b (lo i)
  s.image lo ∪ (Finset.univ \ s).image hi

noncomputable def realS (n v : ℕ) (e : Finset (Fin v)) : Finset (Fin (2^(n-1))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun i : Fin (2^(n-1)) => ∃ u ∈ e, u.val = i.val)

noncomputable def guardS (n v : ℕ) : Finset (Fin (2^(n-1))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun i : Fin (2^(n-1)) => v ≤ i.val)

noncomputable def typesS (n v : ℕ) (F : Finset (Finset (Fin v))) : Finset (Finset (Fin (2^(n-1)))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  F.image (realS n v) ∪ {Finset.univ, guardS n v}

noncomputable def worksS (n v : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (K D : ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ a : Finset (Fin (2^(n-1))) → Nat, (typesS n v F).sum a = K ∧
    validS n D (fun x => (typesS n v F).sum (fun s => if x ∈ blockS n b row s then a s else 0))

theorem insert_inj' {α : Type*} {i1 i2 : DecidableEq α} {b : α} {x y : Finset α}
    (hx : b ∉ x) (hy : b ∉ y)
    (h : @Insert.insert _ _ (@Finset.instInsert α i1) b x =
      @Insert.insert _ _ (@Finset.instInsert α i2) b y) : x = y := by
  ext z
  have := congrArg (z ∈ ·) h
  simp only [mem_insert', eq_iff_iff] at this
  by_cases hz : z = b
  · subst hz; simp [hx, hy]
  · simpa [hz] using this

section blk
variable {n : ℕ} {b : Fin n} {row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}}

theorem lo_mem_block (i : Fin (2^(n-1))) (s : Finset (Fin (2^(n-1)))) :
    (row i).val ∈ blockS n b row s ↔ i ∈ s := by
  unfold blockS
  simp only [mem_union', mem_image', mem_sdiff', Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨i', _, h⟩)
    · have : i' = i := row.injective (Subtype.ext h)
      rwa [← this]
    · exfalso
      have hb : b ∈ (row i).val := by rw [← h]; exact mem_insert'.mpr (Or.inl rfl)
      exact (row i).2 hb
  · intro h; exact Or.inl ⟨i, h, rfl⟩

theorem hi_mem_block (i : Fin (2^(n-1))) (s : Finset (Fin (2^(n-1)))) :
    insert b (row i).val ∈ blockS n b row s ↔ i ∉ s := by
  unfold blockS
  simp only [mem_union', mem_image', mem_sdiff', Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i', _, h⟩ | ⟨i', hi', h⟩)
    · exfalso
      have hb : b ∈ (row i').val := by rw [h]; exact Finset.mem_insert_self _ _
      exact (row i').2 hb
    · have := insert_inj' (row i').2 (row i).2 h
      have : i' = i := row.injective (Subtype.ext this)
      rwa [← this]
  · intro h
    refine Or.inr ⟨i, h, ?_⟩
    ext z; simp only [mem_insert']

theorem sum_filter_b (G : Finset (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), G u = ∑ i, G (row i).val := by
  rw [Finset.sum_subtype (p := fun u => b ∉ u) _ (fun x => by simp)]
  exact (Equiv.sum_comp row (fun x => G x.val)).symm

/-- Replaces L_meta_60339's `valid_iff'` + `flip_crit` step (which went through
`PEqualNP.GraphSampleDistance.criterion`) by L_meta_60341's self-contained `valid_iff_sum_min`. -/
theorem valid_iff_b (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (hn : 2 ≤ n) (K D : ℕ) (w : Finset (Fin n) → ℕ)
    (hw : ∀ u, b ∉ u → w u + w (insert b u) = K) :
    validS n D w ↔ D ≤ ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), min (w u) (w (insert b u)) := by
  have h := PEqualNP.Outside.L_meta_171431_aux.A.valid_iff_sum_min b hn row K D w
    (fun i => hw _ (row i).2)
  have hK : ∀ i : Fin (2^(n-1)), K - w (row i).val = w (insert b (row i).val) := by
    intro i
    have := hw _ (row i).2
    omega
  rw [sum_filter_b (row := row)]
  simp only [hK] at h
  unfold validS keepsS
  convert h

theorem works_iff1 (hn : 2 ≤ n) (v : ℕ) (F : Finset (Finset (Fin v))) (K D : ℕ) :
    worksS n v b row F K D ↔ ∃ a : Finset (Fin (2^(n-1))) → ℕ, (typesS n v F).sum a = K ∧
      D ≤ ∑ i, min (∑ s ∈ typesS n v F, if i ∈ s then a s else 0)
        (∑ s ∈ typesS n v F, if i ∉ s then a s else 0) := by
  unfold worksS
  apply exists_congr
  intro a
  apply and_congr_right
  intro hK
  rw [valid_iff_b row hn K D]
  · rw [sum_filter_b (row := row)]
    apply iff_of_eq; congr 1
    apply Finset.sum_congr rfl; intro i _
    congr 1
    · apply Finset.sum_congr rfl; intro s _
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((lo_mem_block i s).mp h1) h2
      · exact absurd ((lo_mem_block i s).mpr h2) h1
      · rfl
    · apply Finset.sum_congr rfl; intro s _
      split_ifs with h1 h2 h2
      · exact absurd h2 ((hi_mem_block i s).mp h1)
      · rfl
      · rfl
      · exact absurd ((hi_mem_block i s).mpr h2) h1
  · intro u hu
    obtain ⟨i, hi⟩ := row.surjective ⟨u, hu⟩
    have hu' : u = (row i).val := by rw [hi]
    subst hu'
    rw [← hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h1 h2 h2
    · exact absurd ((hi_mem_block i s).mp h2) (not_not.mpr ((lo_mem_block i s).mp h1))
    · simp
    · simp
    · exact absurd ((hi_mem_block i s).mpr (fun h => h1 ((lo_mem_block i s).mpr h))) h2

end blk

section reparam
variable {n v : ℕ}

theorem mem_realS {e : Finset (Fin v)} {i : Fin (2^(n-1))} :
    i ∈ realS n v e ↔ ∃ u ∈ e, u.val = i.val := by
  unfold realS
  simp only [mem_filter', Finset.mem_univ, true_and]

theorem mem_guardS {i : Fin (2^(n-1))} : i ∈ guardS n v ↔ v ≤ i.val := by
  unfold guardS
  simp only [mem_filter', Finset.mem_univ, true_and]

theorem realS_inj (hvP : v < 2^(n-1)) {e e' : Finset (Fin v)}
    (h : realS n v e = realS n v e') : e = e' := by
  ext u
  have := congrArg (fun s => (⟨u.val, by omega⟩ : Fin (2^(n-1))) ∈ s) h
  simp only [mem_realS, eq_iff_iff] at this
  constructor
  · intro hu
    obtain ⟨u', hu', h'⟩ := this.mp ⟨u, hu, rfl⟩
    have : u' = u := Fin.ext h'
    rwa [← this]
  · intro hu
    obtain ⟨u', hu', h'⟩ := this.mpr ⟨u, hu, rfl⟩
    have : u' = u := Fin.ext h'
    rwa [← this]

theorem not_mem_realS_v (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    (⟨v, hvP⟩ : Fin (2^(n-1))) ∉ realS n v e := by
  rw [mem_realS]
  rintro ⟨u, _, h⟩
  have := u.isLt
  simp only at h
  omega

theorem realS_ne_univ (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    realS n v e ≠ Finset.univ := by
  intro h
  exact not_mem_realS_v hvP e (h ▸ Finset.mem_univ _)

theorem realS_ne_guard (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    realS n v e ≠ guardS n v := by
  intro h
  apply not_mem_realS_v hvP e
  rw [h, mem_guardS]

theorem univ_ne_guard (hv : 0 < v) (hvP : v < 2^(n-1)) :
    (Finset.univ : Finset (Fin (2^(n-1)))) ≠ guardS n v := by
  intro h
  have : (⟨0, by omega⟩ : Fin (2^(n-1))) ∈ guardS n v := h ▸ Finset.mem_univ _
  rw [mem_guardS] at this
  simp only at this
  omega

theorem typesS_eq (F : Finset (Finset (Fin v))) :
    typesS n v F = F.image (realS n v) ∪ {Finset.univ, guardS n v} := by
  ext s
  unfold typesS
  simp only [mem_union', mem_image', mem_insert', Finset.mem_singleton]

theorem sum_types (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (g : Finset (Fin (2^(n-1))) → ℕ) :
    ∑ s ∈ typesS n v F, g s = ∑ e ∈ F, g (realS n v e) + (g Finset.univ + g (guardS n v)) := by
  rw [typesS_eq, Finset.sum_union, Finset.sum_image, Finset.sum_pair (univ_ne_guard hv hvP)]
  · intro x _ y _ h; exact realS_inj hvP h
  · rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_insert.mp hs' with h | h
    · exact realS_ne_univ hvP e h
    · exact realS_ne_guard hvP e (Finset.mem_singleton.mp h)

theorem c_lo (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (i : Fin (2^(n-1))) (hi : i.val < v) :
    ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) =
      A Finset.univ + degM F (fun e => A (realS n v e)) ⟨i.val, hi⟩ := by
  rw [sum_types hv hvP]
  have h1 : i ∉ guardS n v := by rw [mem_guardS]; omega
  rw [if_pos (Finset.mem_univ _), if_neg h1]
  unfold degM
  have : ∀ e ∈ F, (if i ∈ realS n v e then A (realS n v e) else 0) =
      (if (⟨i.val, hi⟩ : Fin v) ∈ e then A (realS n v e) else 0) := by
    intro e _
    have hiff : i ∈ realS n v e ↔ (⟨i.val, hi⟩ : Fin v) ∈ e := by
      rw [mem_realS]
      constructor
      · rintro ⟨u, hu, h⟩
        have : u = ⟨i.val, hi⟩ := Fin.ext h
        rwa [← this]
      · intro h; exact ⟨_, h, rfl⟩
    by_cases h : (⟨i.val, hi⟩ : Fin v) ∈ e
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [Finset.sum_congr rfl this]
  beta_reduce
  omega

theorem c_hi (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (i : Fin (2^(n-1))) (hi : v ≤ i.val) :
    ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) = A Finset.univ + A (guardS n v) := by
  rw [sum_types hv hvP]
  have h1 : i ∈ guardS n v := by rw [mem_guardS]; omega
  rw [if_pos (Finset.mem_univ _), if_pos h1]
  have : ∑ e ∈ F, (if i ∈ realS n v e then A (realS n v e) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    rw [mem_realS]
    rintro ⟨u, _, h⟩
    have := u.isLt
    omega
  rw [this]
  omega

theorem c_compl (F : Finset (Finset (Fin v))) (A : Finset (Fin (2^(n-1))) → ℕ) (K : ℕ)
    (hK : (typesS n v F).sum A = K) (i : Fin (2^(n-1))) :
    ∑ s ∈ typesS n v F, (if i ∉ s then A s else 0) =
      K - ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) := by
  have : ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) +
      ∑ s ∈ typesS n v F, (if i ∉ s then A s else 0) = K := by
    rw [← hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [h]
  omega

theorem sum_split (hvP : v < 2^(n-1)) (f : Fin (2^(n-1)) → ℕ) (C : ℕ)
    (hC : ∀ i : Fin (2^(n-1)), v ≤ i.val → f i = C) :
    ∑ i, f i = ∑ u : Fin v, f ⟨u.val, by omega⟩ + (2^(n-1) - v) * C := by
  let G : ℕ → ℕ := fun j => if h : j < 2^(n-1) then f ⟨j, h⟩ else 0
  have e1 : ∑ i, f i = ∑ i : Fin (2^(n-1)), G i.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, dif_pos i.isLt]
  rw [e1, Fin.sum_univ_eq_sum_range G, ← Finset.sum_range_add_sum_Ico _ hvP.le,
    Finset.sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    have : u.val < 2^(n-1) := by omega
    simp only [G, dif_pos this]
  · rw [Finset.sum_congr rfl (g := fun _ => C), Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [G, dif_pos hj.2]
    exact hC _ hj.1

theorem key_sum (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (K : ℕ) (hK : (typesS n v F).sum A = K) :
    ∑ i, min (∑ s ∈ typesS n v F, if i ∈ s then A s else 0)
        (∑ s ∈ typesS n v F, if i ∉ s then A s else 0) =
      ∑ u : Fin v, min (A Finset.univ + degM F (fun e => A (realS n v e)) u)
          (K - (A Finset.univ + degM F (fun e => A (realS n v e)) u)) +
        (2^(n-1) - v) * min (A Finset.univ + A (guardS n v))
          (K - (A Finset.univ + A (guardS n v))) := by
  rw [sum_split hvP _ (min (A Finset.univ + A (guardS n v))
          (K - (A Finset.univ + A (guardS n v))))]
  · congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [c_compl F A K hK, c_lo hv hvP F A _ u.isLt]
  · intro i hi
    rw [c_compl F A K hK, c_hi hv hvP F A i hi]

theorem total_types (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) :
    (typesS n v F).sum A = A Finset.univ + A (guardS n v) + F.sum (fun e => A (realS n v e)) := by
  rw [sum_types hv hvP F A]; omega

end reparam

section arith
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem degM_le_sum (m : Finset (Fin v) → ℕ) (u : Fin v) : degM F m u ≤ F.sum m := by
  unfold degM
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> omega

theorem row_id (c k : ℕ) (h : c ≤ 2 * k) : min c (2 * k - c) + ((c - k) + (k - c)) = k := by
  omega

theorem arith_row (hF : ∀ e ∈ F, e.card = 2) (a k : ℕ) (m : Finset (Fin v) → ℕ)
    (h : a + F.sum m ≤ 2 * k) :
    ∑ u, min (a + degM F m u) (2 * k - (a + degM F m u)) + 2 * F.sum m + v * ((a - k) + (k - a)) =
      v * k + 2 * valM F (k - a) m := by
  have hu : ∀ u, min (a + degM F m u) (2 * k - (a + degM F m u)) + degM F m u + ((a - k) + (k - a))
      = k + 2 * min (degM F m u) (k - a) := fun u => by
    have := degM_le_sum (F := F) m u
    omega
  have := Finset.sum_congr rfl (fun u (_ : u ∈ (Finset.univ : Finset (Fin v))) => hu u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at this
  rw [sum_degM hF] at this
  unfold valM
  have hj : v * ((a - k) + (k - a)) = v * (a - k) + v * (k - a) := mul_add _ _ _
  omega

end arith

theorem main_final (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (k D : ℕ) :
    worksS n v b row F (2*k) D ↔ ∃ a l t : ℕ, a+l+t = 2*k ∧ (0 < t → F.Nonempty) ∧
      D + (2^(n-1)-v)*((a+l-k)+(k-(a+l))) + 2*t + v*((a-k)+(k-a)) ≤
        k*2^(n-1) + 2*min (2*t) (min (t+nuS v F (k-a)) ((k-a)*(v-isoS v F ∅))) := by
  have hP : k * 2^(n-1) = v * k + (2^(n-1) - v) * k := by
    have : v + (2^(n-1) - v) = 2^(n-1) := by omega
    calc k * 2^(n-1) = k * (v + (2^(n-1) - v)) := by rw [this]
      _ = v * k + (2^(n-1) - v) * k := by ring
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 : n - 1 = 0 := by omega
    rw [h0, pow_zero] at hvP
    omega
  rw [works_iff1 hn2]
  constructor
  · rintro ⟨A, hK, hD⟩
    rw [key_sum hv hvP F A _ hK] at hD
    rw [total_types hv hvP] at hK
    refine ⟨A Finset.univ, A (guardS n v), F.sum (fun e => A (realS n v e)), by omega, ?_, ?_⟩
    · intro ht
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at ht
      omega
    · have h1 := arith_row hF (A Finset.univ) k (fun e => A (realS n v e)) (by omega)
      have h2 := row_id (A Finset.univ + A (guardS n v)) k (by omega)
      have h4 : (2^(n-1) - v) * min (A Finset.univ + A (guardS n v))
            (2 * k - (A Finset.univ + A (guardS n v))) +
          (2^(n-1) - v) * ((A Finset.univ + A (guardS n v) - k) +
            (k - (A Finset.univ + A (guardS n v)))) = (2^(n-1) - v) * k := by
        rw [← mul_add, h2]
      have hc := le_min (valM_le_two hF (k - A Finset.univ) (fun e => A (realS n v e)))
        (le_min (cover_upper hF (k - A Finset.univ) (fun e => A (realS n v e)))
          (valM_le_iso hF (k - A Finset.univ) (fun e => A (realS n v e))))
      omega
  · rintro ⟨a, l, t, hsum, hne, hD⟩
    obtain ⟨m, hm, hcov⟩ := cover_lower hF (k - a) t hne
    let A : Finset (Fin (2^(n-1))) → ℕ := fun s =>
      if s = Finset.univ then a else if s = guardS n v then l else
        ∑ e ∈ F, if realS n v e = s then m e else 0
    have hAu : A Finset.univ = a := if_pos rfl
    have hAg : A (guardS n v) = l := by
      simp only [A, (univ_ne_guard hv hvP).symm, ↓reduceIte]
    have hAe : ∀ e ∈ F, A (realS n v e) = m e := by
      intro e he
      simp only [A, realS_ne_univ hvP e, realS_ne_guard hvP e, ↓reduceIte]
      rw [Finset.sum_congr rfl (g := fun e' => if e' = e then m e' else 0), Finset.sum_ite_eq' F e m,
        if_pos he]
      intro e' _
      by_cases h : e' = e
      · subst h; simp
      · rw [if_neg (fun h' => h (realS_inj hvP h')), if_neg h]
    have hdeg : ∀ u, degM F (fun e => A (realS n v e)) u = degM F m u := fun u =>
      Finset.sum_congr rfl (fun e he => by simp only [hAe e he])
    have hFs : F.sum (fun e => A (realS n v e)) = t := by
      rw [← hm]; exact Finset.sum_congr rfl (fun e he => hAe e he)
    have hK : (typesS n v F).sum A = 2 * k := by
      rw [total_types hv hvP, hAu, hAg, hFs]; omega
    refine ⟨A, hK, ?_⟩
    rw [key_sum hv hvP F A _ hK, hAu, hAg]
    simp only [hdeg]
    have h1 := arith_row hF a k m (by omega)
    have h2 := row_id (a + l) k (by omega)
    have h4 : (2^(n-1) - v) * min (a + l) (2 * k - (a + l)) +
        (2^(n-1) - v) * ((a + l - k) + (k - (a + l))) = (2^(n-1) - v) * k := by
      rw [← mul_add, h2]
    omega

end PEqualNP.Outside.L_meta_171431_aux.B

namespace PEqualNP.Outside.L_meta_171431_aux

open PEqualNP.Outside.L_meta_171431_aux.B

/-- The statement's `full F j`. -/
noncomputable def fullS (n v : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (j : ℕ) : Prop :=
  worksS n v b row F (v*j) (v/2*j*2^(n-1))

/-- A `j`-regular multigraph on the edges of `F`. -/
def regS {v : ℕ} (F : Finset (Finset (Fin v))) (j : ℕ) : Prop :=
  ∃ m : Finset (Fin v) → ℕ, ∀ u, degM F m u = j

section g1
variable {v : ℕ}

/-- Zero defect bounds every term of the sup. -/
theorem g1_le_of_zero {F : Finset (Finset (Fin v))} {d : ℕ} (hd : defectS v F d = 0)
    (S : Finset (Fin v)) : d * isoS v F S + (d % 2) * oddS v F S ≤ d * S.card := by
  have h1 : d * isoS v F S + (d % 2) * oddS v F S - d * S.card ≤ defectS v F d :=
    Finset.le_sup (f := fun S : Finset (Fin v) => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
      (Finset.mem_univ S)
  rw [hd] at h1
  omega

/-- Every term of the sup bounded gives zero defect. -/
theorem g1_zero_of_all {F : Finset (Finset (Fin v))} {d : ℕ}
    (h : ∀ S : Finset (Fin v), d * isoS v F S + (d % 2) * oddS v F S ≤ d * S.card) :
    defectS v F d = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro S _
  show d * isoS v F S + (d % 2) * oddS v F S - d * S.card ≤ 0
  have := h S
  omega

/-- `full F j` is the Tutte-Berge condition `defect(j) = 0` (from `main_final` at `K = v*j`, `D = v/2*j*P`). -/
theorem full_iff_defect {n : ℕ} (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (hev : v % 2 = 0)
    (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (j : ℕ) :
    fullS n v b row F j ↔ defectS v F j = 0 := by
  have hv2 : 1 ≤ v / 2 := by omega
  have hk : v * j = 2 * (v / 2 * j) := by
    have h1 : v = 2 * (v / 2) := by omega
    calc v * j = 2 * (v / 2) * j := by rw [← h1]
      _ = 2 * (v / 2 * j) := Nat.mul_assoc _ _ _
  have hkj : j ≤ v / 2 * j := by
    have := Nat.mul_le_mul_right j hv2
    rwa [Nat.one_mul] at this
  unfold fullS
  rw [hk, main_final n v b hv hvP row F hF (v / 2 * j) (v / 2 * j * 2 ^ (n - 1))]
  generalize v / 2 * j = k at hk hkj ⊢
  generalize 2 ^ (n - 1) = P at hvP ⊢
  constructor
  · rintro ⟨a, l, t, hs, -, hle⟩
    generalize hd : k - a = d at hle
    have hmin1 := min_le_left (2 * t) (min (t + nuS v F d) (d * (v - isoS v F ∅)))
    have hmin2 := min_le_right (2 * t) (min (t + nuS v F d) (d * (v - isoS v F ∅)))
    have hmin3 := min_le_left (t + nuS v F d) (d * (v - isoS v F ∅))
    have hmin4 := min_le_right (t + nuS v F d) (d * (v - isoS v F ∅))
    have hg1 : (a + l - k) + (k - (a + l)) = 0 ∨
        P - v ≤ (P - v) * ((a + l - k) + (k - (a + l))) := by
      rcases Nat.eq_zero_or_pos ((a + l - k) + (k - (a + l))) with h | h
      · exact Or.inl h
      · right
        have := Nat.mul_le_mul_left (P - v) (show 1 ≤ (a + l - k) + (k - (a + l)) from h)
        rwa [Nat.mul_one] at this
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      have hj : j = 0 := by omega
      subst hj
      exact g1_zero_of_all (fun S => by simp)
    · have hN : nuS v F d = (d * v - defectS v F d) / 2 := rfl
      have hg2 : v * d ≤ v * ((a - k) + d) := Nat.mul_le_mul_left v (Nat.le_add_left d (a - k))
      have hdm : d * (v - isoS v F ∅) ≤ d * v := Nat.mul_le_mul_left d (Nat.sub_le v _)
      have hcomm : d * v = v * d := Nat.mul_comm d v
      have hdv : v ≤ d * v := by
        have := Nat.mul_le_mul_right v (show 1 ≤ d from hdpos)
        rwa [Nat.one_mul] at this
      have h1 : v * d ≤ v * j := by omega
      have h2 : v * j ≤ v * d := by omega
      have h3 : defectS v F d = 0 := by omega
      have hdj : d = j :=
        Nat.le_antisymm (Nat.le_of_mul_le_mul_left h1 hv) (Nat.le_of_mul_le_mul_left h2 hv)
      rw [← hdj]
      exact h3
  · intro hdef
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨0, 0, 0, rfl, fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
      simp
    · have hiso : isoS v F ∅ = 0 := by
        have h0 := g1_le_of_zero hdef ∅
        rw [Finset.card_empty, Nat.mul_zero] at h0
        have h1 : j * isoS v F ∅ = 0 := by omega
        rcases Nat.mul_eq_zero.mp h1 with h | h
        · omega
        · exact h
      have hne : F.Nonempty := by
        have hni : ¬ isolS v F ∅ ⟨0, hv⟩ := by
          intro hiso0
          have hemp := Finset.card_eq_zero.mp ((isoS_eq (v := v) (F := F) (S := ∅)).symm.trans hiso)
          exact Finset.eq_empty_iff_forall_notMem.mp hemp ⟨0, hv⟩
            (mem_filter'.mpr ⟨Finset.mem_univ _, hiso0⟩)
        obtain ⟨e, he, -⟩ := exists_edge_of_not_isol hni
        exact ⟨e, he⟩
      refine ⟨k - j, j, k, by omega, fun _ => hne, ?_⟩
      have e1 : (k - j + j - k) + (k - (k - j + j)) = 0 := by omega
      have e2 : (k - j - k) + (k - (k - j)) = j := by omega
      have e3 : k - (k - j) = j := by omega
      rw [e1, e2, e3, Nat.mul_zero, hiso, Nat.sub_zero]
      have hN : nuS v F j = (j * v - defectS v F j) / 2 := rfl
      have hcomm : j * v = v * j := Nat.mul_comm j v
      omega

/-- `defect(j) = 0` iff `F` carries a `j`-regular multigraph (`exists_dmatch` one way, `weak_main` the other). -/
theorem defect_iff_reg (hev : v % 2 = 0) (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2)
    (j : ℕ) : defectS v F j = 0 ↔ regS F j := by
  have hconst : ∑ _u : Fin v, j = v * j := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  constructor
  · intro hdef
    obtain ⟨M, hdeg, hnu⟩ := exists_dmatch (d := j) F hF
    have hsum := sum_degM hF M
    have hN : nuS v F j = (j * v - defectS v F j) / 2 := rfl
    have hpar : j * v % 2 = 0 := by rw [Nat.mul_mod, hev, Nat.mul_zero, Nat.zero_mod]
    have hcomm : j * v = v * j := Nat.mul_comm j v
    refine ⟨M, fun u => ?_⟩
    by_contra hne
    have hlt : degM F M u < j := lt_of_le_of_ne (hdeg u) hne
    have hs : ∑ w, degM F M w < ∑ _w : Fin v, j :=
      Finset.sum_lt_sum (fun i _ => hdeg i) ⟨u, Finset.mem_univ _, hlt⟩
    rw [hconst] at hs
    omega
  · rintro ⟨m, hm⟩
    apply g1_zero_of_all
    intro S
    have hw := weak_main hF j m S
    have hval : valM F j m = v * j := by
      unfold valM
      simp only [hm, min_self]
      exact hconst
    have h2 : 2 * F.sum m = v * j := by
      rw [← sum_degM hF]
      simp only [hm]
      exact hconst
    have hcomm : j * v = v * j := Nat.mul_comm j v
    omega

end g1
section g2
variable {v : ℕ}

/-- Every component of the graph minus `S` is nonempty. -/
theorem g2_comp_pos {F : Finset (Finset (Fin v))} {S T : Finset (Fin v)} (hT : T ∈ compsS v F S) :
    1 ≤ T.card := by
  obtain ⟨x, hx, h⟩ := mem_compsS.mp hT
  exact Finset.card_pos.mpr ⟨x, (h x).mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩

/-- Splitting a sum of (nonempty) block sizes into the singletons, the odd blocks of size at least three
and an even remainder `2*r`; `r = 0` leaves only blocks of size 1 or 3. -/
theorem g2_split {α : Type*} (C : Finset (Finset α))
    {i1 : DecidablePred (fun T : Finset α => T.card = 1)}
    {i2 : DecidablePred (fun T : Finset α => 3 ≤ T.card ∧ T.card % 2 = 1)}
    (hne : ∀ T ∈ C, 1 ≤ T.card) (s v : ℕ) (hsum : s + ∑ T ∈ C, T.card = v) :
    ∃ r, s + (@Finset.filter _ (fun T : Finset α => T.card = 1) i1 C).card
      + 3 * (@Finset.filter _ (fun T : Finset α => 3 ≤ T.card ∧ T.card % 2 = 1) i2 C).card
      + 2 * r = v ∧
      (r = 0 → ∀ T ∈ C, T.card = 1 ∨ T.card = 3) := by
  rw [Finset.card_filter, Finset.card_filter]
  refine ⟨∑ T ∈ C, (T.card - (if T.card = 1 then 1 else 0)
    - 3 * (if 3 ≤ T.card ∧ T.card % 2 = 1 then 1 else 0)) / 2, ?_, ?_⟩
  · rw [← hsum, Finset.mul_sum, Finset.mul_sum, add_assoc, add_assoc, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro T hT
    have := hne T hT
    split_ifs <;> omega
  · intro hr T hT
    have h0 := (Finset.sum_eq_zero_iff.mp hr) T hT
    have := hne T hT
    split_ifs at h0 <;> omega

/-- A filter that keeps every element, for any decidability instance. -/
theorem g2_filter_all {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α}
    (h : ∀ x ∈ s, p x) : @Finset.filter α p inst s = s :=
  Finset.ext fun x => by
    rw [mem_filter']
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩

/-- The counting identity for any `S`: `s + I + 3*O + 2*r = v`. -/
theorem g2_count (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) :
    ∃ r, S.card + isoS v F S + 3 * oddS v F S + 2 * r = v ∧
      (r = 0 → ∀ T ∈ compsS v F S, T.card = 1 ∨ T.card = 3) := by
  have hsum := sum_comps (F := F) (S := S) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hS : (Finset.univ \ S).card + S.card = v := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  unfold isoS oddS
  exact g2_split (compsS v F S) (fun T hT => g2_comp_pos hT) S.card v (by omega)

theorem g2_le_of_zero {F : Finset (Finset (Fin v))} {d : ℕ} (hd : defectS v F d = 0)
    (S : Finset (Fin v)) : d * isoS v F S + (d % 2) * oddS v F S ≤ d * S.card := by
  have h1 : d * isoS v F S + (d % 2) * oddS v F S - d * S.card ≤ defectS v F d :=
    Finset.le_sup (f := fun S : Finset (Fin v) => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
      (Finset.mem_univ S)
  rw [hd] at h1
  omega

theorem g2_pos_of_ne {F : Finset (Finset (Fin v))} {d : ℕ} (hd : defectS v F d ≠ 0) :
    ∃ S : Finset (Fin v), d * S.card < d * isoS v F S + (d % 2) * oddS v F S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin v)))
    ⟨∅, Finset.mem_univ _⟩
    (fun S : Finset (Fin v) => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
  refine ⟨S, ?_⟩
  have h2 : defectS v F d = d * isoS v F S + (d % 2) * oddS v F S - d * S.card := hS
  omega

/-- The shared count: zero defect at odd `j`, a positive term at odd `h` for `S`, and `v` even give
`I < s` and `O ≥ h + 2`. -/
theorem g2_key {F : Finset (Finset (Fin v))} {h j : ℕ} (hev : v % 2 = 0) (hh : h % 2 = 1)
    (hj : j % 2 = 1) (hdj : defectS v F j = 0) (S : Finset (Fin v))
    (hS : h * S.card < h * isoS v F S + oddS v F S) :
    ∃ r, S.card + isoS v F S + 3 * oddS v F S + 2 * r = v ∧
      (r = 0 → ∀ T ∈ compsS v F S, T.card = 1 ∨ T.card = 3) ∧
      isoS v F S < S.card ∧ h + 2 ≤ oddS v F S := by
  obtain ⟨r, hr, hr0⟩ := g2_count F S
  refine ⟨r, hr, hr0, ?_⟩
  have hjS := g2_le_of_zero hdj S
  rw [hj, one_mul] at hjS
  have hjI : j * isoS v F S ≤ j * S.card := by omega
  have hIs : isoS v F S ≤ S.card := Nat.le_of_mul_le_mul_left hjI (by omega)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hIs
  rw [hc, Nat.mul_add] at hjS hS
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at hjS hS
      omega
    · exact h0
  have h1 : h * 1 ≤ h * c := Nat.mul_le_mul_left h hc1
  have h2 : (h * c) % 2 = c % 2 := by rw [Nat.mul_mod, hh, one_mul, Nat.mod_mod]
  constructor <;> omega

/-- C1's count: an odd degree with zero defect lifts to every odd `h` with `v < 3h+7` (`v` even). -/
theorem defect_lift (hev : v % 2 = 0) (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2)
    (h j : ℕ) (hh : h % 2 = 1) (hj : j % 2 = 1) (hvh : v < 3*h+7) (hdj : defectS v F j = 0) :
    defectS v F h = 0 := by
  by_contra hne
  obtain ⟨S, hS⟩ := g2_pos_of_ne hne
  rw [hh, one_mul] at hS
  obtain ⟨r, hr, -, hlt, hO⟩ := g2_key hev hh hj hdj S hS
  omega

/-- C3's count: at `v = 3h+7`, zero defect at an odd `j` and positive defect at `h` leave a vertex `z` whose
removal splits the rest into exactly `h+2` blocks of three, none with an isolated vertex inside. -/
theorem defect_extract (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2)
    (h j : ℕ) (hh : h % 2 = 1) (hj : j % 2 = 1) (hv3 : v = 3*h+7) (hdj : defectS v F j = 0)
    (hdh : defectS v F h ≠ 0) :
    ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
      (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
      (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ ∀ x ∈ s, ∃ y ∈ s, y ≠ x ∧ ({x, y} : Finset (Fin v)) ∈ F) ∧
      ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s := by
  have hev : v % 2 = 0 := by omega
  obtain ⟨S, hS⟩ := g2_pos_of_ne hdh
  rw [hh, one_mul] at hS
  obtain ⟨r, hr, hr0, hlt, hO⟩ := g2_key hev hh hj hdj S hS
  have hs1 : S.card = 1 := by omega
  have hI0 : isoS v F S = 0 := by omega
  have hr00 : r = 0 := by omega
  have hO2 : oddS v F S = h + 2 := by omega
  have h13 := hr0 hr00
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hs1
  have hno1 : ∀ T ∈ compsS v F {z}, T.card ≠ 1 := by
    intro T hT h1
    unfold isoS at hI0
    have h0 := Finset.card_eq_zero.mp hI0
    have hmem : T ∈ (∅ : Finset (Finset (Fin v))) := by
      rw [← h0]
      exact mem_filter'.mpr ⟨hT, h1⟩
    exact Finset.notMem_empty T hmem
  have hall3 : ∀ T ∈ compsS v F {z}, T.card = 3 := fun T hT => (h13 T hT).resolve_left (hno1 T hT)
  refine ⟨z, compsS v F {z}, ?_, ?_, ?_, ?_⟩
  · have hodd : oddS v F {z} = (compsS v F {z}).card := by
      unfold oddS
      rw [g2_filter_all]
      intro T hT
      have := hall3 T hT
      constructor <;> omega
    omega
  · intro x hx
    have hxS : x ∉ ({z} : Finset (Fin v)) := fun hm => hx (Finset.mem_singleton.mp hm)
    refine ⟨clsS v F {z} x, ⟨clsS_mem hxS, self_mem_clsS hxS⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    exact eq_clsS hs hxs
  · intro s hs
    refine ⟨hall3 s hs, fun hz => mem_comps_alive hs hz (Finset.mem_singleton_self z), ?_⟩
    intro x hxs
    have hxS := mem_comps_alive hs hxs
    have hsx := eq_clsS hs hxs
    have hni : ¬ isolS v F {z} x := by
      intro hiso
      have h1 : s = {x} := hsx.trans (clsS_isol hiso)
      have h2 := hall3 s hs
      rw [h1, Finset.card_singleton] at h2
      omega
    have hex : ∃ y, adjS v F {z} x y := by
      by_contra hno
      exact hni ⟨hxS, fun y hy => hno ⟨y, hy⟩⟩
    obtain ⟨y, hy⟩ := hex
    obtain ⟨-, hyS, hxy, e, he, hxe, hye⟩ := id hy
    refine ⟨y, ?_, fun hyx => hxy hyx.symm, ?_⟩
    · rw [hsx]
      exact mem_clsS.mpr ⟨hyS, Relation.ReflTransGen.single hy⟩
    · rw [pair_eq_of_card (hF e he) hxy hxe hye]
      exact he
  · intro e he
    by_cases hz : z ∈ e
    · exact Or.inl hz
    · right
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hF e he)
      have hxS : x ∉ ({z} : Finset (Fin v)) := by
        intro hm
        rw [Finset.mem_singleton] at hm
        subst hm
        exact hz (Finset.mem_insert_self _ _)
      have hyS : y ∉ ({z} : Finset (Fin v)) := by
        intro hm
        rw [Finset.mem_singleton] at hm
        subst hm
        exact hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hadj : adjS v F {z} x y := ⟨hxS, hyS, hxy, {x, y}, he, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      refine ⟨clsS v F {z} x, clsS_mem hxS, ?_⟩
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact self_mem_clsS hxS
      · exact mem_clsS.mpr ⟨hyS, Relation.ReflTransGen.single hadj⟩

end g2
section g3
variable {v : ℕ}

/-- In a `j`-regular multigraph with `j` odd, an odd vertex set `s` takes an odd (so positive) weight from the
edges meeting it exactly once. -/
theorem g3_W_pos (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) (j : ℕ)
    (hj : j % 2 = 1) (hm : ∀ u, degM F m u = j) (s : Finset (Fin v)) (hs : s.card % 2 = 1) :
    1 ≤ ∑ e ∈ F, if (s.filter (· ∈ e)).card = 1 then m e else 0 := by
  have hc2 : ∀ e ∈ F, (s.filter (· ∈ e)).card ≤ 2 := by
    intro e he
    rw [← hF e he]
    apply Finset.card_le_card
    intro x hx; exact (Finset.mem_filter.mp hx).2
  have hdeg : ∑ u ∈ s, degM F m u =
      2 * (∑ e ∈ F, if (s.filter (· ∈ e)).card = 2 then m e else 0) +
        ∑ e ∈ F, if (s.filter (· ∈ e)).card = 1 then m e else 0 := by
    unfold degM
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have := hc2 e he
    interval_cases h : (s.filter (· ∈ e)).card <;> simp
  rw [Finset.sum_congr rfl (fun u _ => hm u), Finset.sum_const, smul_eq_mul] at hdeg
  have hodd : s.card * j % 2 = 1 := by rw [Nat.mul_mod, hs, hj]
  generalize s.card * j = P at hdeg hodd
  omega

/-- An edge meeting `s` exactly once, when `s` is closed except through `z ∉ s`, is `{z, u}` with `u ∈ s`. -/
theorem g3_one_pair (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (z : Fin v)
    (s : Finset (Fin v)) (hzs : z ∉ s) (hcl : ∀ e ∈ F, (∃ u ∈ e, u ∈ s) → e ⊆ s ∨ z ∈ e)
    (e : Finset (Fin v)) (he : e ∈ F) (h1 : (s.filter (· ∈ e)).card = 1) :
    ∃ u ∈ s, ({z, u} : Finset (Fin v)) = e := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
  have hu' : u ∈ s.filter (· ∈ e) := by rw [hu]; exact Finset.mem_singleton_self u
  rw [Finset.mem_filter] at hu'
  rcases hcl e he ⟨u, hu'.2, hu'.1⟩ with hes | hze
  · exfalso
    have hle : e.card ≤ (s.filter (· ∈ e)).card :=
      Finset.card_le_card (fun t ht => Finset.mem_filter.mpr ⟨hes ht, ht⟩)
    have := hF e he
    omega
  · refine ⟨u, hu'.1, pair_eq_of_card (hF e he) ?_ hze hu'.2⟩
    intro h
    exact hzs (by rw [h]; exact hu'.1)

/-- Each edge is counted (as meeting a block exactly once) by at most one block, and only if it contains `z`. -/
theorem g3_col_le (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (z : Fin v)
    (T : Finset (Finset (Fin v))) (hdis : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → Disjoint s s')
    (hTz : ∀ s ∈ T, z ∉ s) (hcl : ∀ s ∈ T, ∀ e ∈ F, (∃ u ∈ e, u ∈ s) → e ⊆ s ∨ z ∈ e)
    (m : Finset (Fin v) → ℕ) (e : Finset (Fin v)) (he : e ∈ F) :
    ∑ s ∈ T, (if (s.filter (· ∈ e)).card = 1 then m e else 0) ≤ if z ∈ e then m e else 0 := by
  by_cases hze : z ∈ e
  · rw [if_pos hze, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hc : (T.filter (fun s => (s.filter (· ∈ e)).card = 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      obtain ⟨u, hu, hue⟩ := g3_one_pair F hF z a (hTz a ha.1) (hcl a ha.1) e he ha.2
      obtain ⟨u', hu', hue'⟩ := g3_one_pair F hF z b (hTz b hb.1) (hcl b hb.1) e he hb.2
      have hu'e : u' ∈ ({z, u} : Finset (Fin v)) := by
        rw [hue, ← hue']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
      rw [Finset.mem_insert, Finset.mem_singleton] at hu'e
      rcases hu'e with h | h
      · exact (hTz b hb.1 (by rw [← h]; exact hu')).elim
      · by_contra hab
        exact Finset.disjoint_left.mp (hdis a ha.1 b hb.1 hab) hu (by rw [← h]; exact hu')
    calc _ ≤ 1 * m e := Nat.mul_le_mul hc le_rfl
      _ = m e := one_mul _
  · rw [if_neg hze]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro s hs
    refine if_neg (fun h1 => ?_)
    obtain ⟨u, _, hue⟩ := g3_one_pair F hF z s (hTz s hs) (hcl s hs) e he h1
    exact hze (by rw [← hue]; exact Finset.mem_insert_self z {u})

/-- Degree parity: each odd block closed except through `z` takes an odd (so positive) weight from `z`'s edges,
so an odd-regular multigraph has degree at least the number of blocks. -/
theorem star_not_reg (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (z : Fin v)
    (T : Finset (Finset (Fin v))) (hdis : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → Disjoint s s')
    (hT : ∀ s ∈ T, s.card % 2 = 1 ∧ z ∉ s)
    (hcl : ∀ s ∈ T, ∀ e ∈ F, (∃ u ∈ e, u ∈ s) → e ⊆ s ∨ z ∈ e)
    (j : ℕ) (hj : j % 2 = 1) (hreg : regS F j) : T.card ≤ j := by
  obtain ⟨m, hm⟩ := hreg
  have hTz : ∀ s ∈ T, z ∉ s := fun s hs => (hT s hs).2
  calc T.card = ∑ s ∈ T, 1 := Finset.card_eq_sum_ones T
    _ ≤ ∑ s ∈ T, ∑ e ∈ F, (if (s.filter (· ∈ e)).card = 1 then m e else 0) :=
        Finset.sum_le_sum (fun s hs => g3_W_pos F hF m j hj hm s (hT s hs).1)
    _ = ∑ e ∈ F, ∑ s ∈ T, (if (s.filter (· ∈ e)).card = 1 then m e else 0) := Finset.sum_comm
    _ ≤ ∑ e ∈ F, (if z ∈ e then m e else 0) :=
        Finset.sum_le_sum (fun e he => g3_col_le F hF z T hdis hTz hcl m e he)
    _ = j := hm z

/-- C3 (→) shape: in an odd-regular multigraph with the `defect_extract` structure (at least two blocks), every
block is joined to `z` and is a complete triangle. -/
theorem blocks_joined_complete (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (z : Fin v)
    (T : Finset (Finset (Fin v))) (hpart : ∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s)
    (hT : ∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ ∀ x ∈ s, ∃ y ∈ s, y ≠ x ∧ ({x, y} : Finset (Fin v)) ∈ F)
    (hedge : ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s) (hT2 : 2 ≤ T.card)
    (j : ℕ) (hj : j % 2 = 1) (hreg : regS F j) :
    ∀ s ∈ T, (∃ x ∈ s, ({z, x} : Finset (Fin v)) ∈ F) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x, y} : Finset (Fin v)) ∈ F := by
  have hTz : ∀ s ∈ T, z ∉ s := fun s hs => (hT s hs).2.1
  have hdis : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → Disjoint s s' := by
    intro s hs s' hs' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxz : x ≠ z := fun hxz => hTz s hs (hxz ▸ hx)
    obtain ⟨t, _, ht⟩ := hpart x hxz
    exact hne ((ht s ⟨hs, hx⟩).trans (ht s' ⟨hs', hx'⟩).symm)
  have hcl : ∀ s ∈ T, ∀ e ∈ F, (∃ u ∈ e, u ∈ s) → e ⊆ s ∨ z ∈ e := by
    intro s hs e he hu
    rcases hedge e he with hze | ⟨s', hs', hes'⟩
    · exact Or.inr hze
    · left
      obtain ⟨u, hue, hus⟩ := hu
      have huz : u ≠ z := fun huz => hTz s hs (huz ▸ hus)
      obtain ⟨t, _, ht⟩ := hpart u huz
      have h1 := ht s ⟨hs, hus⟩
      have h2 := ht s' ⟨hs', hes' hue⟩
      rw [h1, ← h2]
      exact hes'
  obtain ⟨m, hm⟩ := hreg
  have hW : ∀ s ∈ T, ∃ e ∈ F, (s.filter (· ∈ e)).card = 1 ∧ 0 < m e := by
    intro s hs
    have h1 := g3_W_pos F hF m j hj hm s (by rw [(hT s hs).1])
    have h0 : ∑ e ∈ F, (0 : ℕ) < ∑ e ∈ F, (if (s.filter (· ∈ e)).card = 1 then m e else 0) := by
      rw [Finset.sum_const_zero]
      omega
    obtain ⟨e, he, hlt⟩ := Finset.exists_lt_of_sum_lt h0
    by_cases h : (s.filter (· ∈ e)).card = 1
    · rw [if_pos h] at hlt
      exact ⟨e, he, h, hlt⟩
    · rw [if_neg h] at hlt
      exact absurd hlt (lt_irrefl 0)
  intro s hs
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, h1, _⟩ := hW s hs
    obtain ⟨u, hu, hue⟩ := g3_one_pair F hF z s (hTz s hs) (hcl s hs) e he h1
    exact ⟨u, hu, by rw [hue]; exact he⟩
  · intro x hx y hy hxy
    by_contra hxyF
    -- a second block `s'` gives `z` an edge `e0 = {z, u0}` of positive weight missing `x` and `y`
    obtain ⟨s', hs', hne⟩ := Finset.exists_mem_ne (show 1 < T.card by omega) s
    obtain ⟨e0, he0, h01, hm0⟩ := hW s' hs'
    obtain ⟨u0, hu0, hue0⟩ := g3_one_pair F hF z s' (hTz s' hs') (hcl s' hs') e0 he0 h01
    have hdss : Disjoint s' s := hdis s' hs' s hs hne
    have hnot0 : ∀ a ∈ s, a ∉ e0 := by
      intro a ha hae
      rw [← hue0, Finset.mem_insert, Finset.mem_singleton] at hae
      rcases hae with h | h
      · exact hTz s hs (by rw [← h]; exact ha)
      · exact Finset.disjoint_left.mp hdss hu0 (by rw [← h]; exact ha)
    have hz0 : z ∈ e0 := by
      rw [← hue0]
      exact Finset.mem_insert_self z {u0}
    -- the third vertex `w` of `s`
    have hcard : ((s.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩),
        Finset.card_erase_of_mem hx, (hT s hs).1]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hthird : ∀ t ∈ s, t ≠ x → t ≠ y → t = w := by
      intro t ht htx hty
      have ht' : t ∈ (s.erase x).erase y := Finset.mem_erase.mpr ⟨hty, Finset.mem_erase.mpr ⟨htx, ht⟩⟩
      rw [hw] at ht'
      exact Finset.mem_singleton.mp ht'
    -- every edge at `x` or `y` (not both) contains `z` or `w`
    have hcover : ∀ e ∈ F, (x ∈ e ∨ y ∈ e) → ¬ (x ∈ e ∧ y ∈ e) → z ∈ e ∨ w ∈ e := by
      intro e he hxy1 hnb
      have hmeet : ∃ u ∈ e, u ∈ s := by
        rcases hxy1 with h | h
        · exact ⟨x, h, hx⟩
        · exact ⟨y, h, hy⟩
      rcases hcl s hs e he hmeet with hes | hze
      · right
        by_contra hwe
        apply hnb
        have hsub : e ⊆ {x, y} := by
          intro t ht
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_contra hn
          rw [not_or] at hn
          exact hwe (by rw [← hthird t (hes ht) hn.1 hn.2]; exact ht)
        have heq : e = {x, y} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hF e he])
        rw [heq]
        exact ⟨Finset.mem_insert_self x {y}, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
      · exact Or.inl hze
    have hle : ∀ e ∈ F, (if x ∈ e then m e else 0) + (if y ∈ e then m e else 0) ≤
        (if z ∈ e then m e else 0) + (if w ∈ e then m e else 0) := by
      intro e he
      by_cases hxe : x ∈ e <;> by_cases hye : y ∈ e
      · exact (hxyF (by rw [pair_eq_of_card (hF e he) hxy hxe hye]; exact he)).elim
      · rw [if_pos hxe, if_neg hye]
        rcases hcover e he (Or.inl hxe) (fun h => hye h.2) with h | h
        · rw [if_pos h]; omega
        · rw [if_pos h]; omega
      · rw [if_neg hxe, if_pos hye]
        rcases hcover e he (Or.inr hye) (fun h => hxe h.1) with h | h
        · rw [if_pos h]; omega
        · rw [if_pos h]; omega
      · rw [if_neg hxe, if_neg hye]; omega
    have hlt : (if x ∈ e0 then m e0 else 0) + (if y ∈ e0 then m e0 else 0) <
        (if z ∈ e0 then m e0 else 0) + (if w ∈ e0 then m e0 else 0) := by
      rw [if_neg (hnot0 x hx), if_neg (hnot0 y hy), if_pos hz0]
      omega
    have hsum : degM F m x + degM F m y < degM F m z + degM F m w := by
      unfold degM
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum hle ⟨e0, he0, hlt⟩
    rw [hm x, hm y, hm z, hm w] at hsum
    omega

end g3

section g4
variable {v : ℕ}

theorem g4_degM_add (F : Finset (Finset (Fin v))) (m1 m2 : Finset (Fin v) → ℕ) (u : Fin v) :
    degM F (fun e => m1 e + m2 e) u = degM F m1 u + degM F m2 u := by
  unfold degM
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : u ∈ e <;> simp [h]

theorem g4_degM_sum (F : Finset (Finset (Fin v))) (T : Finset (Finset (Fin v)))
    (f : Finset (Fin v) → Finset (Fin v) → ℕ) (u : Fin v) :
    degM F (fun e => ∑ s ∈ T, f s e) u = ∑ s ∈ T, degM F (f s) u := by
  unfold degM
  rw [eq_comm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : u ∈ e <;> simp [h]

theorem g4_degM_ind (F : Finset (Finset (Fin v))) (e0 : Finset (Fin v)) (he0 : e0 ∈ F) (c : ℕ)
    (u : Fin v) : degM F (fun e => if e = e0 then c else 0) u = if u ∈ e0 then c else 0 := by
  unfold degM
  rw [Finset.sum_eq_single e0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd he0 h

theorem g4_alpha (T : Finset (Finset (Fin v))) (hTne : T.Nonempty) (j : ℕ)
    (hjc : j % 2 = 0 ∨ (T.card ≤ j ∧ T.card % 2 = 1)) :
    ∃ α : Finset (Fin v) → ℕ, (∀ s, α s ≤ j ∧ α s % 2 = j % 2) ∧ ∑ s ∈ T, α s = j := by
  obtain ⟨s0, hs0⟩ := hTne
  have hTc : 1 ≤ T.card := Finset.card_pos.mpr ⟨s0, hs0⟩
  by_cases hj : j % 2 = 0
  · refine ⟨fun s => if s = s0 then j else 0, fun s => ?_, ?_⟩
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      simp [hs0]
  · have hc : T.card ≤ j ∧ T.card % 2 = 1 := hjc.resolve_left hj
    refine ⟨fun s => if s = s0 then j + 1 - T.card else 1, fun s => ?_, ?_⟩
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      rw [← Finset.add_sum_erase T _ hs0]
      have h1 : ∀ s ∈ T.erase s0, (if s = s0 then j + 1 - T.card else 1) = 1 :=
        fun s hs => if_neg (Finset.ne_of_mem_erase hs)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hs0, if_pos rfl,
        smul_eq_mul, mul_one]
      omega

/-- Existence: a star of complete triangles (each joined to `z`) plus disjoint pair edges carries a `j`-regular
multigraph for every even `j`, and for every odd `j` at least the (odd) number of triangles. -/
theorem star_reg (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (z : Fin v)
    (T Pp : Finset (Finset (Fin v))) (hpart : ∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∪ Pp ∧ x ∈ s)
    (hT : ∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z, x} : Finset (Fin v)) ∈ F) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x, y} : Finset (Fin v)) ∈ F)
    (hP : ∀ p ∈ Pp, p.card = 2 ∧ z ∉ p ∧ p ∈ F) (hTne : T.Nonempty)
    (j : ℕ) (hjc : j % 2 = 0 ∨ (T.card ≤ j ∧ T.card % 2 = 1)) : regS F j := by
  obtain ⟨α, hα, hαsum⟩ := g4_alpha T hTne j hjc
  have hch : ∀ s, ∃ x y1 y2 : Fin v, s ∈ T → (x ∈ s ∧ y1 ∈ s ∧ y2 ∈ s ∧ x ≠ y1 ∧ x ≠ y2 ∧
      y1 ≠ y2 ∧ ({z, x} : Finset (Fin v)) ∈ F ∧ ∀ w ∈ s, w = x ∨ w = y1 ∨ w = y2) := by
    intro s
    by_cases hs : s ∈ T
    · obtain ⟨hc, _, ⟨x, hx, hzx⟩, _⟩ := hT s hs
      have hc2 : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hc]
      obtain ⟨y1, y2, hne, he⟩ := Finset.card_eq_two.mp hc2
      have hy1 : y1 ∈ s.erase x := by rw [he]; simp
      have hy2 : y2 ∈ s.erase x := by rw [he]; simp
      rw [Finset.mem_erase] at hy1 hy2
      refine ⟨x, y1, y2, fun _ => ⟨hx, hy1.2, hy2.2, fun h => hy1.1 h.symm, fun h => hy2.1 h.symm,
        hne, hzx, fun w hw => ?_⟩⟩
      by_cases hwx : w = x
      · exact Or.inl hwx
      · have hw' : w ∈ s.erase x := Finset.mem_erase.mpr ⟨hwx, hw⟩
        rw [he, Finset.mem_insert, Finset.mem_singleton] at hw'
        exact Or.inr hw'
    · exact ⟨z, z, z, fun h => absurd h hs⟩
  choose x y1 y2 hxy using hch
  unfold regS
  refine ⟨fun e => (∑ s ∈ T, ((if e = {z, x s} then α s else 0) +
      (if e = {x s, y1 s} then (j - α s) / 2 else 0) + (if e = {x s, y2 s} then (j - α s) / 2 else 0) +
      (if e = {y1 s, y2 s} then (j + α s) / 2 else 0))) + ∑ p ∈ Pp, (if e = p then j else 0),
    fun u => ?_⟩
  rw [g4_degM_add, g4_degM_sum, g4_degM_sum]
  have hTt : ∀ s ∈ T, degM F (fun e => (if e = {z, x s} then α s else 0) +
      (if e = {x s, y1 s} then (j - α s) / 2 else 0) + (if e = {x s, y2 s} then (j - α s) / 2 else 0) +
      (if e = {y1 s, y2 s} then (j + α s) / 2 else 0)) u =
      (if u ∈ ({z, x s} : Finset (Fin v)) then α s else 0) +
      (if u ∈ ({x s, y1 s} : Finset (Fin v)) then (j - α s) / 2 else 0) +
      (if u ∈ ({x s, y2 s} : Finset (Fin v)) then (j - α s) / 2 else 0) +
      (if u ∈ ({y1 s, y2 s} : Finset (Fin v)) then (j + α s) / 2 else 0) := by
    intro s hs
    obtain ⟨hx, hy1, hy2, hxy1, hxy2, hy12, hzx, -⟩ := hxy s hs
    have hpair := (hT s hs).2.2.2
    rw [g4_degM_add, g4_degM_add, g4_degM_add, g4_degM_ind F _ hzx,
      g4_degM_ind F _ (hpair _ hx _ hy1 hxy1), g4_degM_ind F _ (hpair _ hx _ hy2 hxy2),
      g4_degM_ind F _ (hpair _ hy1 _ hy2 hy12)]
  have hPt : ∀ p ∈ Pp, degM F (fun e => if e = p then j else 0) u = if u ∈ p then j else 0 :=
    fun p hp => g4_degM_ind F p (hP p hp).2.2 j u
  rw [Finset.sum_congr rfl hTt, Finset.sum_congr rfl hPt]
  -- a vertex outside every block of `T` gets nothing from that block's four edges
  have hout : ∀ s ∈ T, u ≠ z → u ∉ s →
      (if u ∈ ({z, x s} : Finset (Fin v)) then α s else 0) +
      (if u ∈ ({x s, y1 s} : Finset (Fin v)) then (j - α s) / 2 else 0) +
      (if u ∈ ({x s, y2 s} : Finset (Fin v)) then (j - α s) / 2 else 0) +
      (if u ∈ ({y1 s, y2 s} : Finset (Fin v)) then (j + α s) / 2 else 0) = 0 := by
    intro s hs huz hus
    obtain ⟨hx, hy1, hy2, -⟩ := hxy s hs
    have h1 : u ≠ x s := fun h => hus (h ▸ hx)
    have h2 : u ≠ y1 s := fun h => hus (h ▸ hy1)
    have h3 : u ≠ y2 s := fun h => hus (h ▸ hy2)
    simp [huz, h1, h2, h3]
  by_cases huz : u = z
  · calc _ = ∑ s ∈ T, α s + 0 := by
          congr 1
          · apply Finset.sum_congr rfl
            intro s hs
            obtain ⟨hx, hy1, hy2, -⟩ := hxy s hs
            have hzs := (hT s hs).2.1
            have h1 : z ≠ x s := fun h => hzs (h ▸ hx)
            have h2 : z ≠ y1 s := fun h => hzs (h ▸ hy1)
            have h3 : z ≠ y2 s := fun h => hzs (h ▸ hy2)
            simp [huz, h1, h2, h3]
          · apply Finset.sum_eq_zero
            intro p hp
            rw [huz]
            exact if_neg (hP p hp).2.1
      _ = j := by rw [hαsum, add_zero]
  · obtain ⟨B, ⟨hB, huB⟩, huniq⟩ := hpart u huz
    by_cases hBT : B ∈ T
    · calc _ = j + 0 := by
            congr 1
            · rw [Finset.sum_eq_single B]
              · obtain ⟨hx, hy1, hy2, hxy1, hxy2, hy12, -, hall⟩ := hxy B hBT
                have hzB := (hT B hBT).2.1
                have hz1 : z ≠ x B := fun h => hzB (h ▸ hx)
                have hz2 : z ≠ y1 B := fun h => hzB (h ▸ hy1)
                have hz3 : z ≠ y2 B := fun h => hzB (h ▸ hy2)
                have ha := hα B
                rcases hall u huB with rfl | rfl | rfl
                · simp [hxy1, hxy2, hz1.symm]
                  omega
                · simp [hxy1.symm, hy12, hz2.symm]
                  omega
                · simp [hxy2.symm, hy12.symm, hz3.symm]
                  omega
              · intro s hs hsB
                exact hout s hs huz (fun h => hsB (huniq s ⟨Finset.mem_union_left _ hs, h⟩))
              · intro h
                exact absurd hBT h
            · apply Finset.sum_eq_zero
              intro p hp
              have hup : u ∉ p := by
                intro h
                have hpB := huniq p ⟨Finset.mem_union_right _ hp, h⟩
                have h3 := (hT B hBT).1
                have h2 := (hP p hp).1
                rw [hpB] at h2
                omega
              exact if_neg hup
        _ = j := add_zero j
    · have hBP : B ∈ Pp := (Finset.mem_union.mp hB).resolve_left hBT
      calc _ = 0 + j := by
            congr 1
            · apply Finset.sum_eq_zero
              intro s hs
              refine hout s hs huz (fun h => hBT ?_)
              rw [← huniq s ⟨Finset.mem_union_left _ hs, h⟩]
              exact hs
            · rw [Finset.sum_eq_single B]
              · exact if_pos huB
              · intro p hp hpB
                exact if_neg (fun h => hpB (huniq p ⟨Finset.mem_union_right _ hp, h⟩))
              · intro h
                exact absurd hBP h
        _ = j := zero_add j

end g4

section g5
variable {v : ℕ}

/-- Block index of a nonzero vertex value `n` in C2's graph: triangle `i` is `{3i+1, 3i+2, 3i+3}` for
`i < h+2`, and block `h+2+k` is the pair `{3h+7+2k, 3h+8+2k}`. -/
def g5_blk (h n : ℕ) : ℕ := if n ≤ 3*h+6 then (n-1)/3 else h + 2 + (n - (3*h+7))/2

/-- Block `i` of C2's graph on `Fin w` (the vertex of value `0` is the hub `z`). -/
def g5_B (w h i : ℕ) : Finset (Fin w) :=
  Finset.univ.filter (fun x : Fin w => x.val ≠ 0 ∧ g5_blk h x.val = i)

/-- The triangles of C2's graph. -/
def g5_T (w h : ℕ) : Finset (Finset (Fin w)) := (Finset.range (h+2)).image (g5_B w h)

/-- The pairs of C2's graph. -/
def g5_P (w h : ℕ) : Finset (Finset (Fin w)) :=
  (Finset.Ico (h+2) (h+2+(w-(3*h+7))/2)).image (g5_B w h)

/-- The edges of C2's graph: every pair inside a block, and the hub `z` joined to the vertex of value
`3i+1` of each triangle `i`. -/
def g5_F (w h : ℕ) (z : Fin w) : Finset (Finset (Fin w)) :=
  Finset.univ.filter (fun e : Finset (Fin w) => e.card = 2 ∧ ((∃ s ∈ g5_T w h ∪ g5_P w h, e ⊆ s) ∨
    ∃ x : Fin w, x.val ≠ 0 ∧ x.val ≤ 3*h+6 ∧ x.val % 3 = 1 ∧ e = {z, x}))

theorem g5_mem_B {w h i : ℕ} {x : Fin w} : x ∈ g5_B w h i ↔ x.val ≠ 0 ∧ g5_blk h x.val = i := by
  unfold g5_B
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem g5_mk_mem_B {w h i n : ℕ} (hn : n < w) :
    (⟨n, hn⟩ : Fin w) ∈ g5_B w h i ↔ n ≠ 0 ∧ g5_blk h n = i :=
  g5_mem_B

theorem g5_mem_TP {w h : ℕ} {s : Finset (Fin w)} :
    s ∈ g5_T w h ∪ g5_P w h ↔ ∃ i, i < h+2+(w-(3*h+7))/2 ∧ g5_B w h i = s := by
  unfold g5_T g5_P
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by have := Finset.mem_range.mp hi; omega, rfl⟩
    · exact ⟨i, (Finset.mem_Ico.mp hi).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases hih : i < h+2
    · exact Or.inl ⟨i, Finset.mem_range.mpr hih, rfl⟩
    · exact Or.inr ⟨i, Finset.mem_Ico.mpr ⟨by omega, hi⟩, rfl⟩

theorem g5_mem_F {w h : ℕ} {z : Fin w} {e : Finset (Fin w)} :
    e ∈ g5_F w h z ↔ e.card = 2 ∧ ((∃ s ∈ g5_T w h ∪ g5_P w h, e ⊆ s) ∨
      ∃ x : Fin w, x.val ≠ 0 ∧ x.val ≤ 3*h+6 ∧ x.val % 3 = 1 ∧ e = {z, x}) := by
  unfold g5_F
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem g5_B_tri {w h i : ℕ} (hw : 3*h+7 ≤ w) (hi : i < h+2) :
    g5_B w h i = {⟨3*i+1, by omega⟩, ⟨3*i+2, by omega⟩, ⟨3*i+3, by omega⟩} := by
  ext x
  rw [g5_mem_B]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  unfold g5_blk
  split_ifs <;> omega

theorem g5_B_pair {w h i : ℕ} (hw : 3*h+7 ≤ w) (hi1 : h+2 ≤ i) (hi2 : i < h+2+(w-(3*h+7))/2) :
    g5_B w h i = {⟨3*h+7+2*(i-(h+2)), by omega⟩, ⟨3*h+8+2*(i-(h+2)), by omega⟩} := by
  ext x
  rw [g5_mem_B]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  unfold g5_blk
  split_ifs <;> omega

theorem g5_card_tri {w h i : ℕ} (hw : 3*h+7 ≤ w) (hi : i < h+2) : (g5_B w h i).card = 3 := by
  rw [g5_B_tri hw hi]
  apply Finset.card_eq_three.mpr
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
  · intro hc
    rw [Fin.mk.inj_iff] at hc
    omega

theorem g5_card_pair {w h i : ℕ} (hw : 3*h+7 ≤ w) (hi1 : h+2 ≤ i) (hi2 : i < h+2+(w-(3*h+7))/2) :
    (g5_B w h i).card = 2 := by
  rw [g5_B_pair hw hi1 hi2]
  apply Finset.card_pair
  intro hc
  rw [Fin.mk.inj_iff] at hc
  omega

/-- `c2_graph` with the parity hypothesis `h % 2 = 1` that its conclusion forces: the blocks partition
the `v - 1` vertices other than `z` into `h+2` triangles and pairs, so `v - (3h+7)` is even. -/
theorem g5_c2_graph_odd (h : ℕ) (hh : h % 2 = 1) (hvh : 3*h+7 ≤ v) (hev : v % 2 = 0) :
    ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
      ∃ (z : Fin v) (T Pp : Finset (Finset (Fin v))), T.card = h+2 ∧
        (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∪ Pp ∧ x ∈ s) ∧
        (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z, x} : Finset (Fin v)) ∈ F) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x, y} : Finset (Fin v)) ∈ F) ∧
        (∀ p ∈ Pp, p.card = 2 ∧ z ∉ p ∧ p ∈ F) ∧
        (∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T ∪ Pp, e ⊆ s) := by
  have hv0 : 0 < v := by omega
  have hzB : ∀ i, (⟨0, hv0⟩ : Fin v) ∉ g5_B v h i := fun i hz => (g5_mem_B.mp hz).1 rfl
  refine ⟨g5_F v h ⟨0, hv0⟩, fun e he => (g5_mem_F.mp he).1, ⟨0, hv0⟩, g5_T v h, g5_P v h,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `T.card = h+2`: block `i` contains the vertex of value `3i+1`, whose block index is `i`.
    unfold g5_T
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j _ hij
    have hi' : i < h+2 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hx : (⟨3*i+1, by omega⟩ : Fin v) ∈ g5_B v h j := by
      rw [← hij, g5_mk_mem_B]
      unfold g5_blk
      split_ifs <;> omega
    rw [g5_mk_mem_B] at hx
    obtain ⟨_, hx⟩ := hx
    unfold g5_blk at hx
    split_ifs at hx <;> omega
  · -- every `x ≠ z` lies in exactly the block of index `g5_blk h x.val`.
    intro x hx
    have hx0 : x.val ≠ 0 := fun h0 => hx (Fin.ext h0)
    refine ⟨g5_B v h (g5_blk h x.val), ⟨g5_mem_TP.mpr ⟨_, ?_, rfl⟩, g5_mem_B.mpr ⟨hx0, rfl⟩⟩, ?_⟩
    · have := x.isLt
      unfold g5_blk
      split_ifs <;> omega
    · rintro s ⟨hs, hxs⟩
      obtain ⟨i, _, rfl⟩ := g5_mem_TP.mp hs
      rw [(g5_mem_B.mp hxs).2]
  · intro s hs
    have hs' := hs
    unfold g5_T at hs'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs'
    have hi' : i < h+2 := Finset.mem_range.mp hi
    have hsTP : g5_B v h i ∈ g5_T v h ∪ g5_P v h := Finset.mem_union_left _ hs
    refine ⟨g5_card_tri hvh hi', hzB i, ⟨⟨3*i+1, by omega⟩, ?_, ?_⟩, ?_⟩
    · rw [g5_mk_mem_B]
      unfold g5_blk
      split_ifs <;> omega
    · rw [g5_mem_F]
      refine ⟨Finset.card_pair ?_, Or.inr ⟨⟨3*i+1, by omega⟩, ?_, ?_, ?_, rfl⟩⟩
      · intro hc
        rw [Fin.mk.inj_iff] at hc
        omega
      · show 3*i+1 ≠ 0
        omega
      · show 3*i+1 ≤ 3*h+6
        omega
      · show (3*i+1) % 3 = 1
        omega
    · intro x hx y hy hxy
      rw [g5_mem_F]
      refine ⟨Finset.card_pair hxy, Or.inl ⟨g5_B v h i, hsTP, ?_⟩⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hx, hy⟩
  · intro p hp
    have hp' := hp
    unfold g5_P at hp'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    refine ⟨g5_card_pair hvh hi1 hi2, hzB i, ?_⟩
    rw [g5_mem_F]
    exact ⟨g5_card_pair hvh hi1 hi2, Or.inl ⟨_, Finset.mem_union_right _ hp, Finset.Subset.refl _⟩⟩
  · intro e he
    rcases (g5_mem_F.mp he).2 with hs | ⟨x, _, _, _, rfl⟩
    · exact Or.inr hs
    · exact Or.inl (Finset.mem_insert_self _ _)

/-- C2's graph: `z`, `h+2` complete triangles each joined to `z` at one vertex, the rest paired off. -/
theorem c2_graph (h : ℕ) (hh : h % 2 = 1) (hvh : 3*h+7 ≤ v) (hev : v % 2 = 0) :
    ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
      ∃ (z : Fin v) (T Pp : Finset (Finset (Fin v))), T.card = h+2 ∧
        (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∪ Pp ∧ x ∈ s) ∧
        (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z, x} : Finset (Fin v)) ∈ F) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x, y} : Finset (Fin v)) ∈ F) ∧
        (∀ p ∈ Pp, p.card = 2 ∧ z ∉ p ∧ p ∈ F) ∧
        (∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T ∪ Pp, e ⊆ s) := by
  exact g5_c2_graph_odd h hh hvh hev

end g5

section main31

/-- The row's three conjuncts, with `full` as `fullS` and standard instances inside the proof (the instance
argument is the statement's `letI` one at the glue). -/
theorem main31 (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (hev : v % 2 = 0) (h : ℕ) (hh : h % 2 = 1)
    [inst : DecidableEq (Fin v)] :
    ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
        (∃ j : ℕ, j % 2 = 1 ∧ fullS n v b row F j) → fullS n v b row F h) ↔ v < 3*h+7) ∧
    (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
        ∀ j : ℕ, fullS n v b row F j ↔ j % 2 = 0 ∨ h+2 ≤ j) ∧
    (v = 3*h+7 → ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
        (((∃ j : ℕ, j % 2 = 1 ∧ fullS n v b row F j) ∧ ¬ fullS n v b row F h) ↔
          ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
            (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
            (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
              ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
            ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s)) := by
  obtain rfl : inst = instDecidableEqFin v := Subsingleton.elim _ _
  have hfr : ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
      ∀ j, fullS n v b row F j ↔ regS F j :=
    fun F hF j => (full_iff_defect b hv hvP row hev F hF j).trans (defect_iff_reg hev F hF j)
  have hblk : ∀ (F : Finset (Finset (Fin v))) (z : Fin v) (T Pp : Finset (Finset (Fin v))),
      (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∪ Pp ∧ x ∈ s) → (∀ s ∈ T, z ∉ s) →
      (∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T ∪ Pp, e ⊆ s) →
      (∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → Disjoint s s') ∧
      (∀ s ∈ T, ∀ e ∈ F, (∃ u ∈ e, u ∈ s) → e ⊆ s ∨ z ∈ e) := by
    intro F z T Pp hpart hz hedge
    refine ⟨fun s hs s' hs' hne => ?_, fun s hs e he hu => ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      have hxz : x ≠ z := fun hxz => hz s hs (hxz ▸ hx)
      obtain ⟨t, _, ht⟩ := hpart x hxz
      exact hne ((ht s ⟨Finset.mem_union_left _ hs, hx⟩).trans
        (ht s' ⟨Finset.mem_union_left _ hs', hx'⟩).symm)
    · rcases hedge e he with hze | ⟨s', hs', hes'⟩
      · exact Or.inr hze
      · left
        obtain ⟨u, hue, hus⟩ := hu
        have huz : u ≠ z := fun huz => hz s hs (huz ▸ hus)
        obtain ⟨t, _, ht⟩ := hpart u huz
        have h1 := ht s ⟨Finset.mem_union_left _ hs, hus⟩
        have h2 := ht s' ⟨hs', hes' hue⟩
        rw [h1, ← h2]
        exact hes'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hall
    by_contra hlt
    have hge : 3*h+7 ≤ v := Nat.le_of_not_lt hlt
    obtain ⟨F, hF, z, T, Pp, hTc, hpart, hT, hP, hedge⟩ := c2_graph h hh hge hev
    have hTz : ∀ s ∈ T, z ∉ s := fun s hs => (hT s hs).2.1
    obtain ⟨hdis, hcl⟩ := hblk F z T Pp hpart hTz hedge
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, hTc]
      omega
    have hreg2 : regS F (h+2) :=
      star_reg F hF z T Pp hpart hT hP hTne (h+2) (Or.inr ⟨by omega, by omega⟩)
    have hfull : fullS n v b row F h := hall F hF ⟨h+2, by omega, (hfr F hF _).mpr hreg2⟩
    have hle := star_not_reg F hF z T hdis
      (fun s hs => ⟨by have := (hT s hs).1; omega, hTz s hs⟩) hcl h hh ((hfr F hF h).mp hfull)
    omega
  · intro hvh F hF hex
    obtain ⟨j, hj, hfj⟩ := hex
    rw [full_iff_defect b hv hvP row hev F hF] at hfj ⊢
    exact defect_lift hev F hF h j hh hj hvh hfj
  · intro hge
    obtain ⟨F, hF, z, T, Pp, hTc, hpart, hT, hP, hedge⟩ := c2_graph h hh hge hev
    refine ⟨F, hF, fun j => ?_⟩
    rw [hfr F hF j]
    have hTz : ∀ s ∈ T, z ∉ s := fun s hs => (hT s hs).2.1
    obtain ⟨hdis, hcl⟩ := hblk F z T Pp hpart hTz hedge
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, hTc]
      omega
    constructor
    · intro hreg
      by_contra hno
      have hj : j % 2 = 1 := by omega
      have hle := star_not_reg F hF z T hdis
        (fun s hs => ⟨by have := (hT s hs).1; omega, hTz s hs⟩) hcl j hj hreg
      omega
    · intro hj
      apply star_reg F hF z T Pp hpart hT hP hTne j
      rcases hj with hj | hj
      · exact Or.inl hj
      · by_cases hj2 : j % 2 = 0
        · exact Or.inl hj2
        · exact Or.inr ⟨by omega, by omega⟩
  · intro hv3 F hF
    constructor
    · rintro ⟨⟨j, hj, hfj⟩, hnh⟩
      rw [full_iff_defect b hv hvP row hev F hF] at hfj hnh
      obtain ⟨z, T, hTc, hpart, hT, hedge⟩ := defect_extract F hF h j hh hj hv3 hfj hnh
      have hreg : regS F j := (defect_iff_reg hev F hF j).mp hfj
      have hjc := blocks_joined_complete F hF z T hpart hT hedge (by omega) j hj hreg
      exact ⟨z, T, hTc, hpart, fun s hs => ⟨(hT s hs).1, (hT s hs).2.1, (hjc s hs).1, (hjc s hs).2⟩,
        hedge⟩
    · rintro ⟨z, T, hTc, hpart, hT, hedge⟩
      have hpart' : ∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∪ ∅ ∧ x ∈ s := by
        simpa only [Finset.union_empty] using hpart
      have hedge' : ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T ∪ ∅, e ⊆ s := by
        simpa only [Finset.union_empty] using hedge
      have hTz : ∀ s ∈ T, z ∉ s := fun s hs => (hT s hs).2.1
      obtain ⟨hdis, hcl⟩ := hblk F z T ∅ hpart' hTz hedge'
      have hTne : T.Nonempty := by
        rw [← Finset.card_pos, hTc]
        omega
      refine ⟨⟨h+2, by omega, (hfr F hF _).mpr ?_⟩, fun hfh => ?_⟩
      · exact star_reg F hF z T ∅ hpart' hT (fun p hp => absurd hp (Finset.notMem_empty p)) hTne (h+2)
          (Or.inr ⟨by omega, by omega⟩)
      · have hle := star_not_reg F hF z T hdis
          (fun s hs => ⟨by have := (hT s hs).1; omega, hTz s hs⟩) hcl h hh ((hfr F hF h).mp hfh)
        omega

end main31

end PEqualNP.Outside.L_meta_171431_aux

theorem PEqualNP.Outside.L_meta_171431 : (
∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      let full := fun (F : Finset (Finset (Fin v))) (h : Nat) => works F (v*h) (v/2*h*P)
      v % 2 = 0 → ∀ h : Nat, h % 2 = 1 →
        ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
           (∃ j : Nat, j % 2 = 1 ∧ full F j) → full F h) ↔ v < 3*h+7) ∧
        (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
          ∀ j : Nat, full F j ↔ j % 2 = 0 ∨ h+2 ≤ j) ∧
        (v = 3*h+7 → ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
          (((∃ j : Nat, j % 2 = 1 ∧ full F j) ∧ ¬ full F h) ↔
            ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
              (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
              (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
                ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
              ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s))
) := by
  exact fun n v b hv hvP row hev h hh =>
    PEqualNP.Outside.L_meta_171431_aux.main31 n v b hv hvP row hev h hh
      (inst := fun x y => Classical.propDecidable (x = y))

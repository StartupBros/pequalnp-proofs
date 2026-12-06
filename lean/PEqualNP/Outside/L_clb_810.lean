import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_810

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def og (n j : ℕ) : Gate := ⟨GateOp.or, if j = 0 then [0] else [n + j - 1, j]⟩

def orPre (n m : ℕ) : Circuit := ⟨(List.range m).map (og n), n + m - 1⟩

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_pre (n : ℕ) (x : List Bool) (hx : x.length = n) :
    ∀ t, t ≤ n →
      (((List.range t).map (og n)).foldl stepW x).length = n + t ∧
      (1 ≤ t → (((List.range t).map (og n)).foldl stepW x).getD (n + t - 1) false
          = (x.take t).any id) ∧
      (∀ i, i < n → (((List.range t).map (og n)).foldl stepW x).getD i false = x.getD i false) := by
  intro t
  induction t with
  | zero => intro _; simp [hx]
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    set W := ((List.range t).map (og n)).foldl stepW x with hW
    have hl : (stepW W (og n t)).length = n + (t + 1) := by
      simp [stepW, h1]; omega
    refine ⟨hl, ?_, ?_⟩
    · intro _
      have hpos : (stepW W (og n t)).getD (n + (t + 1) - 1) false
          = (og n t).op.eval ((og n t).inputs.map fun i => W.getD i false) := by
        have : n + (t + 1) - 1 = W.length := by omega
        rw [this]; simp [stepW]
      rw [hpos]
      by_cases ht0 : t = 0
      · subst ht0
        have hWx : W = x := by simp [hW]
        rw [hWx]
        cases x with
        | nil => simp at hx; omega
        | cons a l => simp [og, GateOp.eval]
      · have hw : W.getD (n + t - 1) false = (x.take t).any id := h2 (by omega)
        have hx2 : W.getD t false = x.getD t false := h3 t (by omega)
        have : (x.take (t + 1)).any id = ((x.take t).any id || x.getD t false) := by
          rw [List.take_succ]
          have : x[t]? = some (x.getD t false) := by
            rw [List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem (by omega : t < x.length)]; simp
          rw [this]; simp
        rw [this]
        simp only [List.getD_eq_getElem?_getD] at hw hx2 ⊢
        simp [og, ht0, GateOp.eval, hw, hx2, Bool.or_comm]
    · intro i hi
      have : (stepW W (og n t)).getD i false = W.getD i false := by
        unfold stepW
        rw [List.getD_append _ _ _ _ (by rw [h1]; omega)]
      rw [this, h3 i hi]

theorem tri (a : ℕ) : (a + 1) * a / 2 + (a + 1) = (a + 2) * (a + 1) / 2 := by
  have : (a + 2) * (a + 1) = (a + 1) * a + 2 * (a + 1) := by ring
  rw [this]; omega

theorem decode : ∀ w idx : ℕ, idx < w * (w - 1) / 2 →
    ∃ i j : ℕ, i < j ∧ j < w ∧ idx = j * (j - 1) / 2 + i := by
  intro w
  induction w with
  | zero => intro idx h; simp at h
  | succ w ih =>
    intro idx h
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw; simp at h
    · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have e1 : (w' + 1 + 1) * (w' + 1 + 1 - 1) / 2 = (w' + 2) * (w' + 1) / 2 := by
        have : w' + 1 + 1 - 1 = w' + 1 := by omega
        rw [this]
      rw [e1] at h
      have e2 : (w' + 1) * (w' + 1 - 1) / 2 = (w' + 1) * w' / 2 := by simp
      by_cases hlt : idx < (w' + 1) * w' / 2
      · obtain ⟨i, j, h1, h2, h3⟩ := ih idx (by rw [e2]; exact hlt)
        exact ⟨i, j, h1, by omega, h3⟩
      · have := tri w'
        refine ⟨idx - (w' + 1) * w' / 2, w' + 1, by omega, by omega, ?_⟩
        have : (w' + 1) * (w' + 1 - 1) / 2 = (w' + 1) * w' / 2 := by simp
        rw [this]; omega

theorem idx_lt (i j w : ℕ) (hij : i < j) (hjw : j < w) :
    j * (j - 1) / 2 + i < w * (w - 1) / 2 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have e : j' + 1 - 1 = j' := by omega
  rw [e]
  have h1 := tri j'
  have h2 : (j' + 2) * (j' + 1) / 2 ≤ w * (w - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  omega

theorem eval_pre (n m : ℕ) (x : List Bool) (hx : x.length = n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (orPre n m).eval x = (x.take m).any id := by
  have := (wires_pre n x hx m hmn).2.1 hm
  unfold Circuit.eval Circuit.wires orPre
  exact this

end PEqualNP.Outside.L_clb_810

theorem PEqualNP.Outside.L_clb_810 : ∀ (q k c : ℕ), 2 ≤ k → k ≤ q →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 D ∧
    D.size ≤ (q - k + 2) * (q - k + 1) / 2 ∧
    (∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      D.eval (List.ofFn x) = true) ∧
    ∃ S : Finset (Fin q → Fin c), S.card + c ^ (k - 1) ≤ c ^ q ∧
      ∀ χ : Fin q → Fin c, χ ∉ S → ∀ x : Fin (q * (q - 1) / 2) → Bool,
        (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
        D.eval (List.ofFn x) = false := by
  intro q k c hk hkq
  classical
  have hm1 : 1 ≤ (q - k + 2) * (q - k + 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    nlinarith
  have hmn : (q - k + 2) * (q - k + 1) / 2 ≤ q * (q - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have e1 : (q - k + 2) * (q - k + 1) / 2 = (q - k + 2) * (q - k + 2 - 1) / 2 := by
    have : q - k + 2 - 1 = q - k + 1 := by omega
    rw [this]
  set m := (q - k + 2) * (q - k + 1) / 2 with hm
  set w := q - k + 2 with hw
  have hlen : ∀ x : Fin (q * (q - 1) / 2) → Bool, (List.ofFn x).length = q * (q - 1) / 2 := by
    intro x; simp
  have hget : ∀ x : Fin (q * (q - 1) / 2) → Bool, ∀ idx, (h : idx < m) →
      (List.ofFn x).getD idx false = (List.ofFn x)[idx]'(by rw [hlen]; omega) := by
    intro x idx h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)]; simp
  refine ⟨PEqualNP.Outside.L_clb_810.orPre (q * (q - 1) / 2) m, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_810.orPre, List.mem_map, List.mem_range] at hg
    obtain ⟨j, _, rfl⟩ := hg
    unfold PEqualNP.Outside.L_clb_810.og
    by_cases hj : j = 0 <;> simp [hj]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, PEqualNP.Outside.L_clb_810.orPre]
  · intro x ⟨K, hK, hcl⟩
    rw [PEqualNP.Outside.L_clb_810.eval_pre _ _ _ (hlen x) hm1 hmn]
    have hfar : (K.filter (fun v : Fin q => ¬ v.val < w)).card ≤ k - 2 := by
      have : (K.filter (fun v : Fin q => ¬ v.val < w)).card ≤ (Finset.Ico w q).card := by
        apply Finset.card_le_card_of_injOn (fun v : Fin q => v.val)
        · intro v hv
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hv
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, v.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
      simpa [hw] using this.trans (by simp; omega)
    have hnear : 1 < (K.filter (fun v : Fin q => v.val < w)).card := by
      have := Finset.card_filter_add_card_filter_not (s := K) (fun v : Fin q => v.val < w)
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hnear
    simp only [Finset.mem_filter] at ha hb
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have key : ∃ i ∈ K, ∃ j ∈ K, i.val < j.val ∧ j.val < w := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨a, ha.1, b, hb.1, h, hb.2⟩
      · exact ⟨b, hb.1, a, ha.1, h, ha.2⟩
    obtain ⟨i, hi, j, hj, hij, hjw⟩ := key
    have hlt := PEqualNP.Outside.L_clb_810.idx_lt i.val j.val w hij hjw
    have h1 := hcl i hi j hj hij
    rw [hget x _ (by rw [e1]; exact hlt)] at h1
    rw [List.any_eq_true]
    refine ⟨(List.ofFn x)[j.val * (j.val - 1) / 2 + i.val]'(by rw [hlen]; omega), ?_, by simpa using h1⟩
    have : ((List.ofFn x).take m)[j.val * (j.val - 1) / 2 + i.val]'(by simp [hlen]; omega)
        = (List.ofFn x)[j.val * (j.val - 1) / 2 + i.val]'(by rw [hlen]; omega) := List.getElem_take ..
    rw [← this]
    exact List.getElem_mem _
  · refine ⟨Finset.univ.filter (fun χ : Fin q → Fin c =>
        ¬ ∀ a b : Fin q, a.val < w → b.val < w → χ a = χ b), ?_, ?_⟩
    · have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q → Fin c)))
        (fun χ : Fin q → Fin c => ∀ a b : Fin q, a.val < w → b.val < w → χ a = χ b)
      have hT : c ^ (k - 1) ≤ (Finset.univ.filter (fun χ : Fin q → Fin c =>
          ∀ a b : Fin q, a.val < w → b.val < w → χ a = χ b)).card := by
        have hinj := Finset.card_le_card_of_injOn
          (s := (Finset.univ : Finset (Fin (k - 1) → Fin c)))
          (t := Finset.univ.filter (fun χ : Fin q → Fin c =>
            ∀ a b : Fin q, a.val < w → b.val < w → χ a = χ b))
          (fun f v => f ⟨v.val - (w - 1), by have := v.isLt; omega⟩) ?_ ?_
        · simpa using hinj
        · intro f _
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          intro a b ha hb
          have e3 : a.val - (w - 1) = b.val - (w - 1) := by omega
          simp only [e3]
        · intro f _ g _ hfg
          funext i
          have := congrFun hfg ⟨w - 1 + i.val, by have := i.isLt; omega⟩
          simpa using this
      have hc : (Finset.univ : Finset (Fin q → Fin c)).card = c ^ q := by simp
      rw [hc] at hsum
      omega
    · intro χ hχ x hx
      have hχ' : ∀ a b : Fin q, a.val < w → b.val < w → χ a = χ b := by
        by_contra hcon; exact hχ (by simpa using hcon)
      rw [PEqualNP.Outside.L_clb_810.eval_pre _ _ _ (hlen x) hm1 hmn]
      rw [Bool.eq_false_iff, Ne, List.any_eq_true]
      rintro ⟨b, hb, hbt⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
      have hidx' : idx < m := by
        have := hidx; simp [hlen] at this; exact this.1
      obtain ⟨i, j, hij, hjw, hid⟩ := PEqualNP.Outside.L_clb_810.decode w idx (by rw [← e1]; exact hidx')
      have hjq : j < q := by omega
      have hx' := hx ⟨i, by omega⟩ ⟨j, hjq⟩ hij
      simp only at hx'
      rw [← hid] at hx'
      have hcc : χ ⟨i, by omega⟩ = χ ⟨j, hjq⟩ := hχ' _ _ (by simpa using by omega) hjw
      rw [hget x idx hidx'] at hx'
      simp [hcc] at hx'
      have : ((List.ofFn x).take m)[idx]'hidx = (List.ofFn x)[idx]'(by rw [hlen]; omega) :=
        List.getElem_take ..
      rw [this] at hbt
      simp [hx'] at hbt

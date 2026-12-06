import Mathlib
import PEqualNP.Defs

-- adapted from L_clb_792 (split lemma, itself adapted from merged L_clb_470)
namespace PEqualNP.Outside.L_clb_813

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Monotone2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])


theorem leF_trans {n : ℕ} {a b c : Fin n → Bool} (h1 : LeF a b) (h2 : LeF b c) : LeF a c :=
  fun i hi => h2 i (h1 i hi)

theorem chain_sub {n : ℕ} (H : ℕ → Set (Fin n → Bool)) (hnest : ∀ t, H t ⊆ H (t + 1)) :
    ∀ a d, H a ⊆ H (a + d)
  | a, 0 => fun _ hx => hx
  | a, d + 1 => fun x hx => hnest (a + d) (chain_sub H hnest a d hx)

theorem base (n T L s : ℕ) (H : ℕ → Set (Fin n → Bool)) (C : Circuit) (b : Fin n → Bool)
    (hL : 1 ≤ L) (hb : b ∈ H 0)
    (hf : ∀ t, t ≤ L → ∀ x ∈ H t, LeF b x → C.eval (List.ofFn x) = false)
    (hC : FanInTwo C) (hs : C.size ≤ s) (h0 : notCount C = 0) :
    ∃ t, t < L ∧ ∃ (h : Fin n → Bool) (M : Circuit), h ∈ H t ∧ LeF b h ∧ Monotone2 M ∧
      M.size ≤ s + T ∧
      (∀ x, LeF h x → C.eval (List.ofFn x) = true → M.eval (List.ofFn x) = true) ∧
      (∀ x ∈ H (t + 1), LeF h x → M.eval (List.ofFn x) = false) :=
  ⟨0, by omega, b, C, hb, fun i hi => hi, mono2_of C hC h0, by omega, fun x _ h => h,
    fun x hx hbx => hf 1 hL x hx hbx⟩

theorem gen (n : ℕ) : ∀ (T L s : ℕ) (H : ℕ → Set (Fin n → Bool)) (C : Circuit) (b : Fin n → Bool),
    2 ^ T ≤ L → (∀ t, H t ⊆ H (t + 1)) → b ∈ H 0 →
    (∀ t, t ≤ L → ∀ x ∈ H t, LeF b x → C.eval (List.ofFn x) = false) →
    FanInTwo C → C.size ≤ s → notCount C ≤ T →
    ∃ t, t < L ∧ ∃ (h : Fin n → Bool) (M : Circuit), h ∈ H t ∧ LeF b h ∧ Monotone2 M ∧
      M.size ≤ s + T ∧
      (∀ x, LeF h x → C.eval (List.ofFn x) = true → M.eval (List.ofFn x) = true) ∧
      (∀ x ∈ H (t + 1), LeF h x → M.eval (List.ofFn x) = false) := by
  intro T
  induction T with
  | zero =>
    intro L s H C b hL hnest hb hf hC hs hT
    exact base n 0 L s H C b (by simpa using hL) hb hf hC hs (by omega)
  | succ T ih =>
    intro L s H C b hL hnest hb hf hC hs hT
    have hpow : 2 ^ (T + 1) = 2 * 2 ^ T := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    by_cases h0 : notCount C = 0
    · exact base n (T + 1) L s H C b (by omega) hb hf hC hs h0
    · have hc : 0 < notCount C := Nat.pos_of_ne_zero h0
      obtain ⟨Bv, C0, D, hmono, hC0, hs0, hn0, he0, hD, hsD, hnD, heD, hDt⟩ := split n C hC hc
      by_cases hex : ∃ h' ∈ H (2 ^ T), LeF b h' ∧ Bv h' = true
      · obtain ⟨h', hh', hbh', hBh'⟩ := hex
        obtain ⟨t', ht', h, M, hhH, hh'h, hM, hMs, hM1, hM2⟩ :=
          ih (L - 2 ^ T) s (fun i => H (2 ^ T + i)) C0 h' (by omega) (fun t => hnest _) hh'
            (by
              intro t ht x hx hh'x
              have hBx := hmono h' x hh'x hBh'
              rw [he0 x hBx]
              exact hf (2 ^ T + t) (by omega) x hx (leF_trans hbh' hh'x))
            hC0 (by omega) (by omega)
        refine ⟨2 ^ T + t', by omega, h, M, hhH, leF_trans hbh' hh'h, hM, by omega, ?_, ?_⟩
        · intro x hxh hCx
          apply hM1 x hxh
          have hBx := hmono h' x (leF_trans hh'h hxh) hBh'
          exact (he0 x hBx).trans hCx
        · intro x hx hxh
          exact hM2 x hx hxh
      · have hex' : ∀ h' ∈ H (2 ^ T), LeF b h' → Bv h' = false := by
          intro h' hh' hbh'
          by_contra hne
          exact hex ⟨h', hh', hbh', by simpa using hne⟩
        obtain ⟨t, ht, h, M, hhH, hbh, hM, hMs, hM1, hM2⟩ :=
          ih (2 ^ T) (s + 1) H D b le_rfl hnest hb
            (by
              intro t ht x hx hbx
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
              have hx' : x ∈ H (2 ^ T) := by rw [hd]; exact chain_sub H hnest t d hx
              have hBv := hex' x hx' hbx
              exact (heD x hBv).trans (hf t (by omega) x hx hbx))
            hD (by omega) (by omega)
        refine ⟨t, by omega, h, M, hhH, hbh, hM, by omega, ?_, hM2⟩
        intro x hxh hCx
        apply hM1 x hxh
        cases hBx : Bv x
        · exact (heD x hBx).trans hCx
        · exact hDt x hBx

end PEqualNP.Outside.L_clb_813


theorem PEqualNP.Outside.L_clb_813 : ∀ (n L s T : ℕ) (H : Fin (L + 1) → Set (Fin n → Bool)) (C : PEqualNP.CircuitLowerBounds.Circuit),
  2 ^ T ≤ L →
  (∀ t : Fin L, H ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ⊆ H ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) →
  (fun _ : Fin n => false) ∈ H 0 →
  (∀ (t : Fin (L + 1)) (x : Fin n → Bool), x ∈ H t → C.eval (List.ofFn x) = false) →
  PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  ∃ (t : Fin L) (h : Fin n → Bool) (M : PEqualNP.CircuitLowerBounds.Circuit),
    h ∈ H ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ∧
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s + T ∧
    (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) →
      C.eval (List.ofFn x) = true → M.eval (List.ofFn x) = true) ∧
    (∀ x : Fin n → Bool, x ∈ H ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ →
      (∀ i : Fin n, h i = true → x i = true) → M.eval (List.ofFn x) = false) := by
  intro n L s T H C h2 hnest h0 hfalse hC hs hT
  let H' : ℕ → Set (Fin n → Bool) := fun k => H ⟨min k L, by omega⟩
  have hH' : ∀ k (hk : k < L + 1), H' k = H ⟨k, hk⟩ := by
    intro k hk
    exact congrArg H (Fin.ext (Nat.min_eq_left (by omega)))
  have hnest' : ∀ k, H' k ⊆ H' (k + 1) := by
    intro k
    by_cases hk : k < L
    · rw [hH' k (by omega), hH' (k + 1) (by omega)]
      exact hnest ⟨k, hk⟩
    · have e : (⟨min k L, by omega⟩ : Fin (L + 1)) = ⟨min (k + 1) L, by omega⟩ :=
        Fin.ext (by simp only; omega)
      show H ⟨min k L, _⟩ ⊆ H ⟨min (k + 1) L, _⟩
      rw [e]
  have e0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp)
  obtain ⟨t, ht, h, M, hhH, -, hM, hMs, hM1, hM2⟩ :=
    PEqualNP.Outside.L_clb_813.gen n T L s H' C (fun _ => false) h2 hnest'
      (by rw [hH' 0 (by omega), e0]; exact h0)
      (by
        intro t ht x hx _
        rw [hH' t (by omega)] at hx
        exact hfalse ⟨t, by omega⟩ x hx)
      hC hs hT
  refine ⟨⟨t, ht⟩, h, M, ?_, hM, hMs, ?_, ?_⟩
  · rw [hH' t (by omega)] at hhH
    exact hhH
  · intro x hxh hCx
    exact hM1 x hxh hCx
  · intro x hx hxh
    have hx' : x ∈ H' (t + 1) := by
      rw [hH' (t + 1) (by omega)]
      exact hx
    exact hM2 x hx' hxh

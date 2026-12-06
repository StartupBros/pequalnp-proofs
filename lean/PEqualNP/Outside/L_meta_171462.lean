import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171462

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def notCount (gs : List Gate) : ℕ := (gs.filter (fun g => g.op.eval [true] = false)).length

theorem notCount_append (a b : List Gate) : notCount (a ++ b) = notCount a + notCount b := by
  simp [notCount, List.filter_append]

theorem notCount_cons (g : Gate) (gs : List Gate) :
    notCount (g :: gs) = (if g.op.eval [true] = false then 1 else 0) + notCount gs := by
  by_cases h : g.op.eval [true] = false
  · simp [notCount, List.filter_cons, h]; omega
  · simp [notCount, List.filter_cons, h]

theorem notCount_zero (gs : List Gate) (h : notCount gs = 0) :
    ∀ g ∈ gs, ¬ g.op.eval [true] = false := by
  intro g hg hf
  unfold notCount at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  exact h g hg (by simpa using hf)

theorem split_not (gs : List Gate) (h : notCount gs ≠ 0) :
    ∃ pre g post, gs = pre ++ g :: post ∧ notCount pre = 0 ∧ g.op.eval [true] = false := by
  induction gs with
  | nil => simp [notCount] at h
  | cons g gs ih =>
    by_cases hg : g.op.eval [true] = false
    · exact ⟨[], g, gs, by simp, by simp [notCount], hg⟩
    · have h' : notCount gs ≠ 0 := by
        rw [notCount_cons] at h; simpa [hg] using h
      obtain ⟨pre, g', post, e, hp, hg'⟩ := ih h'
      refine ⟨g :: pre, g', post, by simp [e], ?_, hg'⟩
      rw [notCount_cons]; simp [hg, hp]

theorem wires_append (gs1 gs2 : List Gate) (o : ℕ) (x : List Bool) :
    (Circuit.mk (gs1 ++ gs2) o).wires x
      = (Circuit.mk gs2 o).wires ((Circuit.mk gs1 o).wires x) := by
  simp [Circuit.wires, List.foldl_append]

theorem wires_cons (g : Gate) (gs : List Gate) (o : ℕ) (x : List Bool) :
    (Circuit.mk (g :: gs) o).wires x
      = (Circuit.mk gs o).wires (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := by
  simp [Circuit.wires]

theorem wires_nil (o : ℕ) (x : List Bool) : (Circuit.mk [] o).wires x = x := by
  simp [Circuit.wires]

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem wires_extends (gs : List Gate) (o : ℕ) (x : List Bool) :
    ∃ r, (Circuit.mk gs o).wires x = x ++ r := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [wires_nil]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ r,
      by rw [wires_cons, hr, List.append_assoc]⟩

theorem repl_wires (pre post : List Gate) (g g' : Gate) (o : ℕ) (x : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => ((Circuit.mk pre o).wires x).getD i false)
      = g.op.eval (g.inputs.map fun i => ((Circuit.mk pre o).wires x).getD i false)) :
    (Circuit.mk (pre ++ g' :: post) o).wires x = (Circuit.mk (pre ++ g :: post) o).wires x := by
  rw [wires_append, wires_append, wires_cons, wires_cons, h]

def Le (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true

theorem getD_ge (a : List Bool) (i : ℕ) (h : a.length ≤ i) : a.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_left (a r : List Bool) (i : ℕ) (h : i < a.length) :
    (a ++ r).getD i false = a.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc (a : List Bool) (v : Bool) (i : ℕ) :
    (a ++ [v]).getD i false
      = if i < a.length then a.getD i false else if i = a.length then v else false := by
  by_cases h1 : i < a.length
  · rw [getD_left a [v] i h1]; simp [h1]
  · by_cases h2 : i = a.length
    · subst h2; simp [List.getD_eq_getElem?_getD]
    · rw [getD_ge _ _ (by simp; omega)]; simp [h1, h2]

theorem le_eval (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) {a b : List Bool}
    (hi : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
      g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;>
    simp only [GateOp.eval, List.all_eq_true, List.any_eq_true, List.mem_map, id]
  · rintro h x ⟨j, hj, rfl⟩
    exact hi j (h _ ⟨j, hj, rfl⟩)
  · rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, hi j hx⟩

theorem le_step (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) {a b : List Bool}
    (h : Le a b) :
    Le (a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)])
      (b ++ [g.op.eval (g.inputs.map fun i => b.getD i false)]) := by
  obtain ⟨hl, hi⟩ := h
  refine ⟨by simp [hl], ?_⟩
  intro i hi'
  rw [getD_snoc] at hi' ⊢
  rw [← hl]
  by_cases h1 : i < a.length
  · simp only [h1, ite_true] at hi' ⊢
    exact hi i hi'
  · by_cases h2 : i = a.length
    · subst h2
      simp only [lt_self_iff_false, ite_false, ite_true] at hi' ⊢
      exact le_eval g hg hi hi'
    · simp [h1, h2] at hi'

theorem le_wires (gs : List Gate) (o : ℕ) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ {a b : List Bool}, Le a b → Le ((Circuit.mk gs o).wires a) ((Circuit.mk gs o).wires b) := by
  induction gs with
  | nil => intro a b h; simpa [wires_nil] using h
  | cons g gs ih =>
    intro a b h
    rw [wires_cons, wires_cons]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (le_step g (hgs g (List.mem_cons_self ..)) h)

theorem le_ofFn {n : ℕ} (x y : Fin n → Bool) (h : ∀ i, x i = true → y i = true) :
    Le (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hn : i < n
  · simp [List.getD_eq_getElem?_getD, hn] at hi ⊢
    exact h _ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

def fv (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem le_fv (g : Gate) {a b : List Bool} (h : Le a b) : fv g a = true → fv g b = true := by
  unfold fv
  cases g.inputs with
  | nil => simp
  | cons i is => simpa using h.2 i

theorem fv_idx (g : Gate) (w r : List Bool) (BIG : ℕ) (hB : w.length + r.length < BIG) :
    fv g w = (w ++ r).getD
      (if g.inputs.headD BIG < w.length then g.inputs.headD BIG else BIG) false := by
  unfold fv
  rcases hin : g.inputs with _ | ⟨i, is⟩
  · simp only [List.map_nil, List.headD_nil]
    rw [getD_ge _ _ (by by_cases h : BIG < w.length <;> simp [h] <;> omega)]
  · simp only [List.map_cons, List.headD_cons]
    by_cases hi : i < w.length
    · simp only [hi, ite_true]
      rw [getD_left _ _ _ hi]
    · simp only [hi, ite_false]
      rw [getD_ge w i (by omega), getD_ge _ _ (by simp; omega)]

def gc (c : Bool) : Gate := ⟨if c then GateOp.and else GateOp.or, []⟩

theorem repl_eval (pre post : List Gate) (g : Gate) (o : ℕ) (c : Bool) (w : List Bool)
    (hg : g.op = GateOp.not) (h : (!fv g ((Circuit.mk pre o).wires w)) = c) :
    (Circuit.mk (pre ++ gc c :: post) o).eval w = (Circuit.mk (pre ++ g :: post) o).eval w := by
  unfold Circuit.eval
  have e1 : (gc c).op.eval ((gc c).inputs.map fun i => ((Circuit.mk pre o).wires w).getD i false)
      = c := by cases c <;> simp [gc, GateOp.eval]
  have e2 : g.op.eval (g.inputs.map fun i => ((Circuit.mk pre o).wires w).getD i false)
      = !fv g ((Circuit.mk pre o).wires w) := by rw [hg]; rfl
  rw [repl_wires pre post g (gc c) o w (by rw [e1, e2, h])]

def Ec (pre post : List Gate) (g : Gate) (o n : ℕ) : Circuit :=
  ⟨(pre ++ gc true :: post) ++
    [⟨GateOp.or, [o, if g.inputs.headD (n + (pre.length + 1 + post.length) + 5) < n + pre.length
      then g.inputs.headD (n + (pre.length + 1 + post.length) + 5)
      else n + (pre.length + 1 + post.length) + 5]⟩],
   n + (pre ++ gc true :: post).length⟩

theorem Ec_eval {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (x : Fin n → Bool) :
    (Ec pre post g o n).eval (List.ofFn x)
      = ((Circuit.mk (pre ++ gc true :: post) o).eval (List.ofFn x)
          || fv g ((Circuit.mk pre o).wires (List.ofFn x))) := by
  obtain ⟨r, hr⟩ := wires_extends (gc true :: post) o ((Circuit.mk pre o).wires (List.ofFn x))
  have hW : (Circuit.mk (pre ++ gc true :: post) o).wires (List.ofFn x)
      = (Circuit.mk pre o).wires (List.ofFn x) ++ r := by rw [wires_append, hr]
  have hl1 := wireLength (Circuit.mk pre o) (List.ofFn x)
  have hl2 := wireLength (Circuit.mk (pre ++ gc true :: post) o) (List.ofFn x)
  rw [hW] at hl2
  simp only [List.length_ofFn, List.length_append, List.length_cons] at hl1 hl2
  have hfv := fv_idx g ((Circuit.mk pre o).wires (List.ofFn x)) r
    (n + (pre.length + 1 + post.length) + 5) (by omega)
  have hlen : ((Circuit.mk pre o).wires (List.ofFn x)).length = n + pre.length := by
    simpa using hl1
  rw [hlen] at hfv
  have hO : ∀ o', (Circuit.mk (pre ++ gc true :: post) o').wires (List.ofFn x)
      = (Circuit.mk pre o).wires (List.ofFn x) ++ r := fun o' => by rw [← hW]; rfl
  have hlen2 : ((Circuit.mk pre o).wires (List.ofFn x) ++ r).length
      = n + (pre ++ gc true :: post).length := by
    simp only [List.length_append, List.length_cons]; omega
  unfold Ec Circuit.eval
  rw [wires_append, wires_cons, wires_nil, hO]
  simp only [List.map_cons, List.map_nil, GateOp.eval, hO]
  rw [getD_snoc, ← hfv]
  simp only [hlen2, lt_irrefl, ite_false, ite_true]
  simp

theorem mono_of (C : Circuit) (h : FanInTwo C) (h0 : notCount C.gates = 0) : Monotone2 C := by
  intro g hg
  have h1 := (h g hg).1
  have h2 := notCount_zero _ h0 g hg
  refine ⟨?_, (h g hg).2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  rcases h1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd (by rw [h1]; rfl) h2

theorem notCount_gc (pre post : List Gate) (c : Bool) (hpre : notCount pre = 0) :
    notCount (pre ++ gc c :: post) = notCount post := by
  have : (gc c).op.eval [true] = true := by cases c <;> simp [gc, GateOp.eval]
  rw [notCount_append, notCount_cons, hpre]; simp [this]

theorem fan_repl (pre post : List Gate) (g : Gate) (o : ℕ) (c : Bool)
    (hC : FanInTwo ⟨pre ++ g :: post, o⟩) : FanInTwo ⟨pre ++ gc c :: post, o⟩ := by
  intro g' hg'
  simp only [List.mem_append, List.mem_cons] at hg'
  rcases hg' with h | h | h
  · exact hC g' (by simp [h])
  · subst h
    refine ⟨?_, by simp [gc]⟩
    cases c <;> simp [gc]
  · exact hC g' (by simp [h])

theorem G0 (n L : ℕ) (H : ℕ → (Fin n → Bool) → Prop)
    (hH : ∀ i j y, i ≤ j → j ≤ L → H i y → H j y) (T : ℕ) (C : Circuit) (s a top : ℕ)
    (h0 : Fin n → Bool) (hC : FanInTwo C) (hs : C.size ≤ s) (hn : notCount C.gates = 0)
    (hat : a + 1 ≤ top) (htop : top ≤ L) (ha : H a h0)
    (hyp : ∀ z : Fin n → Bool, (∀ i, h0 i = true → z i = true) → H top z →
        C.eval (List.ofFn z) = false) :
    ∃ t, a ≤ t ∧ t < top ∧ ∃ (h : Fin n → Bool) (M : Circuit), H t h ∧
        (∀ i, h0 i = true → h i = true) ∧ Monotone2 M ∧ M.size ≤ s + T ∧
        (∀ x : Fin n → Bool, (∀ i, h i = true → x i = true) → C.eval (List.ofFn x) = true →
          M.eval (List.ofFn x) = true) ∧
        (∀ y : Fin n → Bool, (∀ i, h i = true → y i = true) → H (t + 1) y →
          M.eval (List.ofFn y) = false) := by
  refine ⟨a, le_refl _, by omega, h0, C, ha, fun i hi => hi, mono_of C hC hn, by omega,
    fun x _ hx => hx, ?_⟩
  intro y hy hHy
  exact hyp y hy (hH (a + 1) top y (by omega) htop hHy)

theorem G (n L : ℕ) (H : ℕ → (Fin n → Bool) → Prop)
    (hH : ∀ i j y, i ≤ j → j ≤ L → H i y → H j y) :
    ∀ (T : ℕ) (C : Circuit) (s a top : ℕ) (h0 : Fin n → Bool),
      FanInTwo C → C.size ≤ s → notCount C.gates ≤ T → a + 2 ^ T ≤ top → top ≤ L → H a h0 →
      (∀ z : Fin n → Bool, (∀ i, h0 i = true → z i = true) → H top z →
        C.eval (List.ofFn z) = false) →
      ∃ t, a ≤ t ∧ t < top ∧ ∃ (h : Fin n → Bool) (M : Circuit), H t h ∧
        (∀ i, h0 i = true → h i = true) ∧ Monotone2 M ∧ M.size ≤ s + T ∧
        (∀ x : Fin n → Bool, (∀ i, h i = true → x i = true) → C.eval (List.ofFn x) = true →
          M.eval (List.ofFn x) = true) ∧
        (∀ y : Fin n → Bool, (∀ i, h i = true → y i = true) → H (t + 1) y →
          M.eval (List.ofFn y) = false) := by
  intro T
  induction T with
  | zero =>
    intro C s a top h0 hC hs hn hat htop ha hyp
    exact G0 n L H hH 0 C s a top h0 hC hs (by omega) (by simpa using hat) htop ha hyp
  | succ T ih =>
    intro C s a top h0 hC hs hn hat htop ha hyp
    have hpow : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by ring
    have hpos : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    by_cases hc : notCount C.gates = 0
    · exact G0 n L H hH (T + 1) C s a top h0 hC hs hc (by omega) htop ha hyp
    obtain ⟨pre, g, post, hgs, hpre, hgnot⟩ := split_not C.gates hc
    rcases C with ⟨gs, o⟩
    simp only at hgs hs hn hC hyp
    subst hgs
    have hgop : g.op = GateOp.not := by
      have h1 := (hC g (by simp)).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h1 | h1 | h1
      · rw [h1] at hgnot; simp [GateOp.eval] at hgnot
      · rw [h1] at hgnot; simp [GateOp.eval] at hgnot
      · exact h1
    have hpre_mono : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or := by
      intro g' hg'
      have h1 := (hC g' (by simp [hg'])).1
      have h2 := notCount_zero pre hpre g' hg'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd (by rw [h1]; rfl) h2
    have hcnt : notCount (pre ++ g :: post) = notCount post + 1 := by
      rw [notCount_append, notCount_cons, hpre]; simp [hgnot]; omega
    have hpost : notCount post ≤ T := by omega
    have hsz : ∀ c : Bool, (Circuit.mk (pre ++ gc c :: post) o).size = (pre ++ g :: post).length := by
      intro c; simp [Circuit.size]
    have Fmono : ∀ z z' : Fin n → Bool, (∀ i, z i = true → z' i = true) →
        fv g ((Circuit.mk pre o).wires (List.ofFn z)) = true →
        fv g ((Circuit.mk pre o).wires (List.ofFn z')) = true :=
      fun z z' h => le_fv g (le_wires pre o hpre_mono (le_ofFn z z' h))
    have hs' : (pre ++ g :: post).length ≤ s := hs
    by_cases hcase : ∃ y : Fin n → Bool, (∀ i, h0 i = true → y i = true) ∧ H (a + 2 ^ T) y ∧
        fv g ((Circuit.mk pre o).wires (List.ofFn y)) = true
    · obtain ⟨y, hy0, hyH, hyF⟩ := hcase
      obtain ⟨t, hat', htt, h, M, hHt, hyh, hMon, hMs, hM1, hM0⟩ :=
        ih (Circuit.mk (pre ++ gc false :: post) o) s (a + 2 ^ T) top y
          (fan_repl pre post g o false hC) (by rw [hsz]; exact hs')
          (by rw [show (Circuit.mk (pre ++ gc false :: post) o).gates = pre ++ gc false :: post from rfl,
            notCount_gc pre post false hpre]; exact hpost)
          (by omega) htop hyH
          (by
            intro z hz hHz
            have hFz := Fmono y z hz hyF
            rw [repl_eval pre post g o false _ hgop (by simp [hFz])]
            exact hyp z (fun i hi => hz i (hy0 i hi)) hHz)
      refine ⟨t, by omega, htt, h, M, hHt, fun i hi => hyh i (hy0 i hi), hMon, by omega, ?_, hM0⟩
      intro x hx hCx
      have hFx := Fmono y x (fun i hi => hx i (hyh i hi)) hyF
      apply hM1 x hx
      rw [repl_eval pre post g o false _ hgop (by simp [hFx])]
      exact hCx
    · have hno : ∀ y : Fin n → Bool, (∀ i, h0 i = true → y i = true) → H (a + 2 ^ T) y →
          fv g ((Circuit.mk pre o).wires (List.ofFn y)) = false := by
        intro y h1 h2
        by_contra hne
        exact hcase ⟨y, h1, h2, by simpa using hne⟩
      have hfanE : FanInTwo (Ec pre post g o n) := by
        intro g' hg'
        have hg2 := fan_repl pre post g o true hC
        simp only [Ec, List.mem_append, List.mem_singleton] at hg'
        rcases hg' with h | h
        · exact hg2 g' (by simpa using h)
        · subst h; simp
      have hnE : notCount (Ec pre post g o n).gates ≤ T := by
        have : (Ec pre post g o n).gates = (pre ++ gc true :: post) ++ [⟨GateOp.or, [o,
          if g.inputs.headD (n + (pre.length + 1 + post.length) + 5) < n + pre.length
            then g.inputs.headD (n + (pre.length + 1 + post.length) + 5)
            else n + (pre.length + 1 + post.length) + 5]⟩] := rfl
        rw [this, notCount_append, notCount_gc pre post true hpre]
        have h3 : notCount [(⟨GateOp.or, [o,
          if g.inputs.headD (n + (pre.length + 1 + post.length) + 5) < n + pre.length
            then g.inputs.headD (n + (pre.length + 1 + post.length) + 5)
            else n + (pre.length + 1 + post.length) + 5]⟩ : Gate)] = 0 := by
          simp [notCount, GateOp.eval]
        omega
      have hszE : (Ec pre post g o n).size ≤ s + 1 := by
        simp [Ec, Circuit.size]; simp at hs'; omega
      obtain ⟨t, hat', htt, h, M, hHt, hyh, hMon, hMs, hM1, hM0⟩ :=
        ih (Ec pre post g o n) (s + 1) a (a + 2 ^ T) h0 hfanE hszE hnE (by omega)
          (by omega) ha
          (by
            intro z hz hHz
            rw [Ec_eval, hno z hz hHz, Bool.or_false,
              repl_eval pre post g o true _ hgop (by simp [hno z hz hHz])]
            exact hyp z hz (hH _ top z (by omega) htop hHz))
      refine ⟨t, hat', by omega, h, M, hHt, hyh, hMon, by omega, ?_, hM0⟩
      intro x hx hCx
      apply hM1 x hx
      rw [Ec_eval]
      by_cases hF : fv g ((Circuit.mk pre o).wires (List.ofFn x)) = true
      · simp [hF]
      · have hF' : fv g ((Circuit.mk pre o).wires (List.ofFn x)) = false := by simpa using hF
        rw [repl_eval pre post g o true _ hgop (by simp [hF']), hF']
        simp [hCx]

end PEqualNP.Outside.L_meta_171462

theorem PEqualNP.Outside.L_meta_171462 : ∀ (n L s T : ℕ) (H : Fin (L + 1) → (Fin n → Bool) → Prop) (P : (Fin n → Bool) → Prop)
    (C : PEqualNP.CircuitLowerBounds.Circuit),
  2 ^ T ≤ L →
  (∀ (t : Fin L) (y : Fin n → Bool),
    H ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ y → H ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ y) →
  (∀ (t : Fin (L + 1)) (y : Fin n → Bool), H t y → ¬ P y) →
  H 0 (fun _ => false) →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → P x → P y) →
  PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  (∀ x : Fin n → Bool, (C.eval (List.ofFn x) = true) ↔ (P x)) →
  ∃ (t : Fin L) (h : Fin n → Bool) (M : PEqualNP.CircuitLowerBounds.Circuit),
    H ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ h ∧
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s + T ∧
    (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → P x →
      M.eval (List.ofFn x) = true) ∧
    (∀ y : Fin n → Bool, (∀ i : Fin n, h i = true → y i = true) →
      H ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ y → M.eval (List.ofFn y) = false) := by
  intro n L s T H P C hT hstep hHP hH0 hmono hFan hsize hnot hCP
  let H' : ℕ → (Fin n → Bool) → Prop := fun t y => ∃ h : t < L + 1, H ⟨t, h⟩ y
  have hd : ∀ d i y, i + d ≤ L → H' i y → H' (i + d) y := by
    intro d
    induction d with
    | zero => intro i y _ h; simpa using h
    | succ d ihd =>
      intro i y hle h
      obtain ⟨hh, hh2⟩ := ihd i y (by omega) h
      exact ⟨by omega, hstep ⟨i + d, by omega⟩ y hh2⟩
  have hH' : ∀ i j y, i ≤ j → j ≤ L → H' i y → H' j y := by
    intro i j y hij hjL h
    have := hd (j - i) i y (by omega) h
    rwa [show i + (j - i) = j by omega] at this
  obtain ⟨t, _, htL, h, M, hHt, _, hMon, hMs, hM1, hM0⟩ :=
    PEqualNP.Outside.L_meta_171462.G n L H' hH' T C s 0 L (fun _ => false) hFan hsize hnot
      (by omega) le_rfl ⟨by omega, hH0⟩
      (by
        intro z _ hz
        obtain ⟨hh, hz'⟩ := hz
        cases hv : C.eval (List.ofFn z)
        · rfl
        · exact absurd ((hCP z).1 hv) (hHP ⟨L, hh⟩ z hz'))
  obtain ⟨hh, hh2⟩ := hHt
  refine ⟨⟨t, htL⟩, h, M, hh2, hMon, hMs, ?_, ?_⟩
  · intro x hx hPx
    exact hM1 x hx ((hCP x).2 hPx)
  · intro y hy hHy
    exact hM0 y hy ⟨by omega, hHy⟩

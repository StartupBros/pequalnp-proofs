import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171469

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Represents

def stepW (W : List Bool) (g : Gate) : List Bool :=
  W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

theorem getD_ge (a : List Bool) (i : ℕ) (h : a.length ≤ i) : a.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_left (a r : List Bool) (i : ℕ) (h : i < a.length) :
    (a ++ r).getD i false = a.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right (a r : List Bool) (i : ℕ) :
    (a ++ r).getD (a.length + i) false = r.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem foldl_map_gen (gen : ℕ → Gate) (l : List ℕ) (W : List Bool)
    (h : ∀ n ∈ l, ∀ i ∈ (gen n).inputs, i < W.length) :
    (l.map gen).foldl stepW W
      = W ++ l.map (fun n => (gen n).op.eval ((gen n).inputs.map fun i => W.getD i false)) := by
  induction l generalizing W with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.foldl_cons]
    have h1 : ∀ n ∈ l, ∀ i ∈ (gen n).inputs, i < (stepW W (gen a)).length := by
      intro n hn i hi
      have := h n (List.mem_cons_of_mem _ hn) i hi
      simp [stepW]; omega
    rw [ih _ h1]
    have e : ∀ n ∈ l, ((gen n).inputs.map fun i => (stepW W (gen a)).getD i false)
        = (gen n).inputs.map fun i => W.getD i false := by
      intro n hn
      apply List.map_congr_left
      intro i hi
      exact getD_left _ _ _ (h n (List.mem_cons_of_mem _ hn) i hi)
    have e2 : l.map (fun n => (gen n).op.eval ((gen n).inputs.map fun i => (stepW W (gen a)).getD i false))
        = l.map (fun n => (gen n).op.eval ((gen n).inputs.map fun i => W.getD i false)) :=
      List.map_congr_left (fun n hn => by rw [e n hn])
    rw [e2]
    simp [stepW]

theorem getD_map_range (f : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

def idx (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => idx b j + if b j = true then 2 ^ j else 0

theorem idx_lt (b : ℕ → Bool) (j : ℕ) : idx b j < 2 ^ j := by
  induction j with
  | zero => simp [idx]
  | succ j ih =>
    simp only [idx, pow_succ]
    split <;> omega

def decAux (off : ℕ) : ℕ → ℕ → ℕ → ℕ → List Gate
  | 0, _, _, _ => []
  | r + 1, j, S, P =>
    ⟨GateOp.not, [off + j]⟩ ::
      ((List.range (2 ^ (j + 1))).map
        (fun n => (⟨GateOp.and, [P + n % 2 ^ j, if n < 2 ^ j then S else off + j]⟩ : Gate))
        ++ decAux off r (j + 1) (S + 1 + 2 ^ (j + 1)) (S + 1))

theorem decAux_length (off : ℕ) (r : ℕ) : ∀ (j S P : ℕ),
    (decAux off r j S P).length + 2 ^ (j + 1) = r + 2 ^ (j + r + 1) := by
  induction r with
  | zero => intro j S P; simp [decAux]
  | succ r ih =>
    intro j S P
    have h := ih (j + 1) (S + 1 + 2 ^ (j + 1)) (S + 1)
    have e : 2 ^ (j + (r + 1) + 1) = 2 ^ (j + 1 + r + 1) := by congr 1; omega
    have e2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := pow_succ' 2 (j + 1)
    simp only [decAux, List.length_cons, List.length_append, List.length_map, List.length_range]
    omega

theorem decAux_fan (off r : ℕ) : ∀ (j S P : ℕ), ∀ g ∈ decAux off r j S P,
    (g.op = GateOp.and ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
  induction r with
  | zero => intro j S P g hg; simp [decAux] at hg
  | succ r ih =>
    intro j S P g hg
    simp only [decAux, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hg
    rcases hg with rfl | ⟨n, _, rfl⟩ | hg
    · simp
    · simp
    · exact ih _ _ _ g hg

theorem dec_step (m a i : ℕ) (bj : Bool) (ha : a < m) (hi : i < 2 * m) :
    (decide (i % m = a) && (if i < m then !bj else bj)) = decide (i = a + if bj = true then m else 0) := by
  by_cases h1 : i < m
  · have : i % m = i := Nat.mod_eq_of_lt h1
    cases bj <;> simp [h1, this] <;> omega
  · have : i % m = i - m := by
      rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    cases bj <;> simp [h1, this] <;> omega

theorem decAux_spec (off : ℕ) (b : ℕ → Bool) : ∀ (r j S P : ℕ) (W : List Bool),
    W.length = S → P + 2 ^ j = S →
    (∀ t, t < j + r → off + t < S ∧ W.getD (off + t) false = b t) →
    (∀ i, i < 2 ^ j → W.getD (P + i) false = decide (i = idx b j)) →
    ∃ R F, (decAux off r j S P).foldl stepW W = W ++ R ∧ F + 2 ^ (j + r) = W.length + R.length ∧
      ∀ i, i < 2 ^ (j + r) → (W ++ R).getD (F + i) false = decide (i = idx b (j + r)) := by
  intro r
  induction r with
  | zero =>
    intro j S P W hW hP _ hD
    exact ⟨[], P, by simp [decAux], by simp; omega, by simpa using hD⟩
  | succ r ih =>
    intro j S P W hW hP hx hD
    have hm : 0 < 2 ^ j := Nat.two_pow_pos j
    have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have hxj := hx j (by omega)
    set m := 2 ^ j with hmdef
    set nv : Bool := !(W.getD (off + j) false) with hnv
    have h1 : stepW W ⟨GateOp.not, [off + j]⟩ = W ++ [nv] := by
      simp [stepW, GateOp.eval, hnv]
    have hW1 : (W ++ [nv]).length = S + 1 := by simp [hW]
    set gen : ℕ → Gate := fun n => (⟨GateOp.and, [P + n % m, if n < m then S else off + j]⟩ : Gate)
      with hgen
    have hgl : ∀ n ∈ List.range (2 ^ (j + 1)), ∀ i ∈ (gen n).inputs, i < (W ++ [nv]).length := by
      intro n _ i hi
      simp only [hgen, List.mem_cons, List.not_mem_nil, or_false] at hi
      have := Nat.mod_lt n hm
      rw [hW1]
      rcases hi with rfl | rfl
      · omega
      · split <;> omega
    have h2 := foldl_map_gen gen (List.range (2 ^ (j + 1))) (W ++ [nv]) hgl
    set A := (List.range (2 ^ (j + 1))).map
      (fun n => (gen n).op.eval ((gen n).inputs.map fun i => (W ++ [nv]).getD i false)) with hA
    have hAl : A.length = 2 ^ (j + 1) := by simp [hA]
    have hfold : (decAux off (r + 1) j S P).foldl stepW W
        = (decAux off r (j + 1) (S + 1 + 2 ^ (j + 1)) (S + 1)).foldl stepW (W ++ [nv] ++ A) := by
      simp only [decAux, List.foldl_cons, h1]
      rw [List.foldl_append]
      show (decAux off r (j + 1) (S + 1 + 2 ^ (j + 1)) (S + 1)).foldl stepW
        ((List.map gen (List.range (2 ^ (j + 1)))).foldl stepW (W ++ [nv])) = _
      rw [h2]
    have hW2 : (W ++ [nv] ++ A).length = S + 1 + 2 ^ (j + 1) := by simp [hW, hAl]; try omega
    have hAval : ∀ i, i < 2 ^ (j + 1) → A.getD i false
        = decide (i = idx b (j + 1)) := by
      intro i hi
      have hi' : i < 2 * m := by omega
      have hia : (A.getD i false) = (decide (i % m = idx b j) && (if i < m then !b j else b j)) := by
        have hmod := Nat.mod_lt i hm
        rw [hA, getD_map_range _ _ _ hi]
        simp only [hgen]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id]
        have g1 : (W ++ [nv]).getD (P + i % m) false = decide (i % m = idx b j) := by
          rw [getD_left _ _ _ (by omega)]; exact hD _ hmod
        have g2 : (W ++ [nv]).getD (if i < m then S else off + j) false
            = (if i < m then !b j else b j) := by
          split
          · have : S = W.length := hW.symm
            rw [this]; have h := getD_right W [nv] 0; rw [Nat.add_zero] at h; rw [h]; have h0 : [nv].getD 0 false = nv := rfl; rw [h0, hnv, hxj.2]
          · rw [getD_left _ _ _ (by omega)]; exact hxj.2
        rw [g1, g2]; simp
      rw [hia, dec_step m (idx b j) i (b j) (idx_lt b j) hi']
      simp only [idx]; rfl
    obtain ⟨R, F, hR, hF, hFD⟩ := ih (j + 1) (S + 1 + 2 ^ (j + 1)) (S + 1) (W ++ [nv] ++ A) hW2
      (by omega)
      (by
        intro t ht
        have := hx t (by omega)
        refine ⟨by omega, ?_⟩
        rw [List.append_assoc, getD_left _ _ _ (by simp [hW]; omega)]
        exact this.2)
      (by
        intro i hi
        rw [List.append_assoc, show S + 1 + i = (W ++ [nv]).length + i by rw [hW1]]
        rw [← List.append_assoc, getD_right]
        exact hAval i hi)
    refine ⟨[nv] ++ A ++ R, F, ?_, ?_, ?_⟩
    · rw [hfold, hR]; simp
    · have e3 : 2 ^ (j + (r + 1)) = 2 ^ (j + 1 + r) := by congr 1; omega
      rw [e3]; simp only [List.length_append, List.length_singleton, hAl] at hF ⊢
      simp only [List.length_append, List.length_singleton] at hW2 hF
      omega
    · intro i hi
      have e3 : j + (r + 1) = j + 1 + r := by omega
      rw [e3] at hi ⊢
      have := hFD i hi
      simpa [List.append_assoc] using this

theorem foldl_len (gs : List Gate) : ∀ (W : List Bool), (gs.foldl stepW W).length = W.length + gs.length := by
  induction gs with
  | nil => intro W; simp
  | cons g gs ih => intro W; rw [List.foldl_cons, ih]; simp [stepW]; omega

theorem getD_ofFn' {n : ℕ} (y : Fin n → Bool) (t : ℕ) (h : t < n) :
    (List.ofFn y).getD t false = y ⟨t, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

-- adapted from merged L_clb_573
theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    PEqualNP.MetaComplexity.tableIndex x = PEqualNP.MetaComplexity.tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

-- adapted from merged L_clb_573
theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), PEqualNP.MetaComplexity.tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [PEqualNP.MetaComplexity.tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

def bitsOf {l : ℕ} (y : Fin l → Bool) (t : ℕ) : Bool := if h : t < l then y ⟨t, h⟩ else false

theorem idx_congr (b b' : ℕ → Bool) : ∀ j, (∀ t, t < j → b t = b' t) → idx b j = idx b' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    simp only [idx]
    rw [ih (fun t ht => h t (by omega)), h j (by omega)]

theorem idx_bits : ∀ {l : ℕ} (y : Fin l → Bool),
    idx (bitsOf y) l = PEqualNP.MetaComplexity.tableIndex y := by
  intro l
  induction l with
  | zero => intro y; simp [idx, PEqualNP.MetaComplexity.tableIndex]
  | succ l ih =>
    intro y
    rw [tableIndex_succ, idx, ← ih (fun i : Fin l => y i.castSucc)]
    have : idx (bitsOf y) l = idx (bitsOf (fun i : Fin l => y i.castSucc)) l := by
      apply idx_congr
      intro t ht
      simp [bitsOf, ht, Nat.lt_succ_of_lt ht]
    rw [this]
    have h2 : bitsOf y l = y (Fin.last l) := by rw [bitsOf, dif_pos (Nat.lt_succ_self l)]; rfl
    rw [h2]

def decLen (k : ℕ) : ℕ := 2 ^ (k + 1) + k - 1

def decGates (off Sc k : ℕ) : List Gate :=
  ⟨GateOp.and, []⟩ :: decAux off k 0 (Sc + 1) Sc

theorem decGates_length (off Sc k : ℕ) : (decGates off Sc k).length = decLen k := by
  have h := decAux_length off k 0 (Sc + 1) Sc
  simp only [zero_add] at h
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [decGates, decLen, List.length_cons]
  omega

theorem decGates_fan (off Sc k : ℕ) : ∀ g ∈ decGates off Sc k,
    (g.op = GateOp.and ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [decGates, List.mem_cons] at hg
  rcases hg with rfl | hg
  · simp
  · exact decAux_fan off k 0 (Sc + 1) Sc g hg

theorem decGates_spec (off : ℕ) (b : ℕ → Bool) (Sc k : ℕ) (W : List Bool)
    (hW : W.length = Sc) (hx : ∀ t, t < k → off + t < Sc ∧ W.getD (off + t) false = b t) :
    ∃ R F, (decGates off Sc k).foldl stepW W = W ++ R ∧ F + 2 ^ k = W.length + R.length ∧
      ∀ i, i < 2 ^ k → (W ++ R).getD (F + i) false = decide (i = idx b k) := by
  have h1 : stepW W ⟨GateOp.and, []⟩ = W ++ [true] := by simp [stepW, GateOp.eval]
  obtain ⟨R, F, hR, hF, hFD⟩ := decAux_spec off b k 0 (Sc + 1) Sc (W ++ [true])
    (by simp [hW]) (by simp)
    (by
      intro t ht
      have := hx t (by omega)
      refine ⟨by omega, ?_⟩
      rw [getD_left _ _ _ (by simp [hW]; omega)]
      exact this.2)
    (by
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      have := getD_right W [true] 0
      rw [hW] at this
      rw [this]; rfl)
  refine ⟨[true] ++ R, F, ?_, ?_, ?_⟩
  · simp only [decGates, List.foldl_cons, h1]
    rw [hR]; simp
  · simp only [zero_add] at hF ⊢
    simp only [List.length_append, List.length_singleton] at hF ⊢
    omega
  · simp only [zero_add] at hFD ⊢
    intro i hi
    have := hFD i hi
    simpa [List.append_assoc] using this

def sigma (k i : ℕ) : ℕ :=
  if i < 2 ^ k then (k + k + decLen k - 2 ^ k) + i
  else if i < 2 * 2 ^ k then (k + k + 2 * decLen k - 2 ^ k) + (i - 2 ^ k)
  else i - 2 * 2 ^ k + (k + k + 2 * decLen k)

def shiftG (σ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map σ⟩

def build (k : ℕ) (M : Circuit) : Circuit :=
  ⟨decGates 0 (k + k) k ++ decGates k (k + k + decLen k) k ++ M.gates.map (shiftG (sigma k)),
    sigma k M.output⟩

theorem sim (σ : ℕ → ℕ) (N B : ℕ) (hσ1 : ∀ i, i < N → σ i < B)
    (hσ2 : ∀ i, N ≤ i → σ i = i - N + B) :
    ∀ (gs : List Gate) (V W : List Bool), N ≤ V.length → W.length + N = V.length + B →
      (∀ i, V.getD i false = W.getD (σ i) false) →
      ∀ i, (gs.foldl stepW V).getD i false = ((gs.map (shiftG σ)).foldl stepW W).getD (σ i) false := by
  intro gs
  induction gs with
  | nil => intro V W _ _ h i; simpa using h i
  | cons g gs ih =>
    intro V W hN hL hI i
    rw [List.foldl_cons, List.map_cons, List.foldl_cons]
    have hv : g.op.eval ((g.inputs.map σ).map fun i => W.getD i false)
        = g.op.eval (g.inputs.map fun i => V.getD i false) := by
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hI a).symm
    apply ih
    · simp [stepW]; omega
    · simp [stepW, shiftG]; omega
    · intro a
      simp only [stepW, shiftG]
      rw [hv]
      by_cases h1 : a < V.length
      · rw [getD_left _ _ _ h1]
        have hs : σ a < W.length := by
          by_cases h3 : a < N
          · have := hσ1 a h3; omega
          · have := hσ2 a (by omega); omega
        rw [getD_left _ _ _ hs]; exact hI a
      · by_cases h2 : a = V.length
        · subst h2
          have hs : σ V.length = W.length := by rw [hσ2 _ hN]; omega
          rw [hs]
          have e1 := getD_right V [g.op.eval (g.inputs.map fun i => V.getD i false)] 0
          have e2 := getD_right W [g.op.eval (g.inputs.map fun i => V.getD i false)] 0
          simp only [Nat.add_zero] at e1 e2
          rw [e1, e2]
        · rw [getD_ge _ _ (by simp; omega)]
          have hs : (W ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]).length ≤ σ a := by
            rw [hσ2 a (by omega)]; simp; omega
          rw [getD_ge _ _ hs]

theorem oneEach_left {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) (h : i < n) :
    (oneEach u v).getD i false = decide (i = u.val) := by
  simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left, h, Fin.ext_iff]

theorem oneEach_right {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) (h : n ≤ i) (h2 : i < n + m) :
    (oneEach u v).getD i false = decide (i - n = v.val) := by
  have : (List.ofFn fun i : Fin n => decide (i = u)).length = n := by simp
  simp only [oneEach, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp [this, h2, Fin.ext_iff, show i - n < m by omega]

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by
  simp [oneEach]

theorem build_correct (k : ℕ) (M : Circuit) {A : Fin (2 ^ k) → Fin (2 ^ k) → Bool}
    (hrep : Represents A M) (x : Fin (k + k) → Bool) :
    (build k M).eval (List.ofFn x) = adjFun A x := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hdl : decLen k + 1 = 2 ^ (k + 1) + k := by
    unfold decLen; omega
  have hdl2 : 2 ^ k ≤ decLen k := by omega
  set W0 : List Bool := List.ofFn x with hW0def
  have hW0 : W0.length = k + k := by simp [hW0def]
  set yR : Fin k → Bool := fun i => x (Fin.castAdd k i) with hyR
  set yC : Fin k → Bool := fun i => x (Fin.natAdd k i) with hyC
  obtain ⟨R1, F1, hR1, hF1, hD1⟩ := decGates_spec 0 (bitsOf yR) (k + k) k W0 hW0
    (by
      intro t ht
      refine ⟨by omega, ?_⟩
      rw [zero_add, hW0def, getD_ofFn' _ _ (by omega)]
      simp [bitsOf, ht, hyR]
      try rfl)
  have hl1 : R1.length = decLen k := by
    have h := foldl_len (decGates 0 (k + k) k) W0
    rw [hR1, decGates_length] at h
    simp at h; omega
  obtain ⟨R2, F2, hR2, hF2, hD2⟩ := decGates_spec k (bitsOf yC) (k + k + decLen k) k (W0 ++ R1)
    (by simp [hW0, hl1])
    (by
      intro t ht
      refine ⟨by omega, ?_⟩
      rw [getD_left _ _ _ (by simp [hW0]; omega), hW0def, getD_ofFn' _ _ (by omega)]
      simp [bitsOf, ht, hyC]
      first | rfl | exact congrArg x (Fin.ext (Nat.add_comm _ _)))
  have hl2 : R2.length = decLen k := by
    have h := foldl_len (decGates k (k + k + decLen k) k) (W0 ++ R1)
    rw [hR2, decGates_length] at h
    simp [hW0, hl1] at h; omega
  set Wd : List Bool := W0 ++ R1 ++ R2 with hWd
  have hWdl : Wd.length = k + k + 2 * decLen k := by simp [hWd, hW0, hl1, hl2]; omega
  have hgates : (build k M).wires (List.ofFn x)
      = (M.gates.map (shiftG (sigma k))).foldl stepW Wd := by
    rw [wires_eq]
    simp only [build, List.foldl_append]
    rw [hR1, hR2]
  set u : Fin (2 ^ k) := Fin.ofNat (2 ^ k) (PEqualNP.MetaComplexity.tableIndex yR) with hu
  set w : Fin (2 ^ k) := Fin.ofNat (2 ^ k) (PEqualNP.MetaComplexity.tableIndex yC) with hw
  have huv : u.val = PEqualNP.MetaComplexity.tableIndex yR := by
    simp [hu, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (tableIndex_lt _)
  have hwv : w.val = PEqualNP.MetaComplexity.tableIndex yC := by
    simp [hw, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (tableIndex_lt _)
  have hinit : ∀ i, (oneEach u w).getD i false = Wd.getD (sigma k i) false := by
    intro i
    by_cases h1 : i < 2 ^ k
    · have hs : sigma k i = F1 + i := by
        unfold sigma; rw [if_pos h1]; congr 1; omega
      rw [hs, oneEach_left _ _ _ h1, hWd, getD_left _ _ _ (by simp [hW0, hl1]; omega),
        hD1 i h1, idx_bits, huv]
    · by_cases h2 : i < 2 * 2 ^ k
      · have hs : sigma k i = F2 + (i - 2 ^ k) := by
          unfold sigma; rw [if_neg h1, if_pos h2]; congr 1; simp [hW0, hl1, hl2] at hF2; omega
        rw [hs, oneEach_right _ _ _ (by omega) (by omega), hD2 _ (by omega), idx_bits, hwv]
      · have hs : sigma k i = i - 2 * 2 ^ k + (k + k + 2 * decLen k) := by
          unfold sigma; rw [if_neg h1, if_neg h2]
        rw [hs, getD_ge _ _ (by rw [oneEach_len]; omega), getD_ge _ _ (by omega)]
  have hsim := sim (sigma k) (2 * 2 ^ k) (k + k + 2 * decLen k)
    (by
      intro i hi
      unfold sigma
      split_ifs <;> omega)
    (by
      intro i hi
      unfold sigma
      rw [if_neg (by omega), if_neg (by omega)])
    M.gates (oneEach u w) Wd (by rw [oneEach_len]; omega) (by rw [oneEach_len]; omega) hinit M.output
  have hmeval : M.eval (oneEach u w) = (M.gates.foldl stepW (oneEach u w)).getD M.output false := rfl
  have hr := hrep u w
  have hadj : adjFun A x = A u w := rfl
  rw [hadj, ← hr, hmeval, hsim]
  show ((build k M).wires (List.ofFn x)).getD (sigma k M.output) false = _
  rw [hgates]

theorem build_size (k : ℕ) (M : Circuit) :
    (build k M).size = 2 * decLen k + M.size := by
  simp [Circuit.size, build, decGates_length]; omega

theorem build_fan (k : ℕ) (M : Circuit) (hM : Monotone2 M) : FanInTwo (build k M) := by
  intro g hg
  simp only [build, List.mem_append, List.mem_map] at hg
  rcases hg with (hg | hg) | ⟨g', hg', rfl⟩
  · have := decGates_fan _ _ _ g hg
    refine ⟨?_, this.2⟩
    rcases this.1 with h | h <;> simp [h]
  · have := decGates_fan _ _ _ g hg
    refine ⟨?_, this.2⟩
    rcases this.1 with h | h <;> simp [h]
  · have := hM g' hg'
    refine ⟨?_, by simpa [shiftG] using this.2⟩
    have h := this.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    simp only [shiftG]
    tauto

end PEqualNP.Outside.L_meta_171469

theorem PEqualNP.Outside.L_meta_171469 : ∀ (k d : ℕ) (A : Fin (2 ^ k) → Fin (2 ^ k) → Bool),
  ¬ PEqualNP.MetaComplexity.HasCircuitSize (k + k) (PEqualNP.Represents.adjFun A) (8 * 2 ^ k + 2 ^ k / d + 2 * k) →
  ¬ PEqualNP.Represents.RepSizeAtMost A (4 * 2 ^ k + 2 ^ k / d) := by
  intro k d A hno hrep
  obtain ⟨M, hmono, hsize, hrep⟩ := hrep
  apply hno
  refine ⟨PEqualNP.Outside.L_meta_171469.build k M,
    PEqualNP.Outside.L_meta_171469.build_fan k M hmono, ?_,
    fun x => PEqualNP.Outside.L_meta_171469.build_correct k M hrep x⟩
  rw [PEqualNP.Outside.L_meta_171469.build_size]
  have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hdl : PEqualNP.Outside.L_meta_171469.decLen k + 1 = 2 ^ (k + 1) + k := by
    unfold PEqualNP.Outside.L_meta_171469.decLen; omega
  generalize 2 ^ k / d = q at *
  omega

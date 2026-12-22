module

public import ChvatalSankoff31b.Automaton

@[expose] public section

namespace ChvatalSankoff31b

/-- Number of canonical states in the `S**^{red}(4,3)` certificate. -/
def numStates : Nat := 7054

/-- Tree depth (`2^13 = 8192 ≥ 7054`). -/
def certDepth : Nat := 13

/-- Lower bound on positive Perron-Frobenius witness entries `V_i`. -/
def certVMin : Nat := 57993

/-- Exact integer parameters: `z = 137 / 1000`, `λ = 1756329 / 10^7`. -/
def certZNum : Nat := 137
def certZDen : Nat := 1000
def certLamNum : Nat := 1756329
def certLamDen : Nat := 10000000

/-- Scaled integer weights for `z * sumB + (z^2 / λ) * sumC ≤ vi` (divided by `1000`):
- `wB = 137 * 1756329 = 240617073`
- `wC = 137^2 * 10000 = 187690000`
- `wRHS = 1000 * 1756329 = 1756329000`. -/
def certWB : Nat := 240617073
def certWC : Nat := 187690000
def certWRHS : Nat := 1756329000

/-- Balanced binary tree storing each canonical state `(code, val)` together with its 12 packed
transition hints `(h0..h11)` for the 12 moves (`down 0..3`, `right 0..3`, `diag 0..3`),
indexed by the LSB bits of `idx`. -/
inductive CertTree where
  | leaf (code val h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : Nat)
  | node (l r : CertTree)

/-- Fast lookup of `(code, val)` at index `idx`. -/
def CertTree.getCodeVal : Nat → CertTree → Nat → Nat × Nat
  | 0, .leaf c v _ _ _ _ _ _ _ _ _ _ _ _, _ => (c, v)
  | _ + 1, .leaf c v _ _ _ _ _ _ _ _ _ _ _ _, _ => (c, v)
  | 0, .node l _, _ => CertTree.getCodeVal 0 l 0
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then CertTree.getCodeVal d l (idx / 2)
    else CertTree.getCodeVal d r (idx / 2)

/-- Lookup of a specific hint slot `k ∈ {0..11}` at index `idx`. -/
def CertTree.getHint : Nat → CertTree → Nat → Nat → Nat
  | 0, .leaf _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, _, k =>
    match k with
    | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
    | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7
    | 8 => h8 | 9 => h9 | 10 => h10 | _ => h11
  | _ + 1, .leaf _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, _, k =>
    match k with
    | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
    | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7
    | 8 => h8 | 9 => h9 | 10 => h10 | _ => h11
  | 0, .node l _, _, k => CertTree.getHint 0 l 0 k
  | d + 1, .node l r, idx, k =>
    if idx % 2 == 0 then CertTree.getHint d l (idx / 2) k
    else CertTree.getHint d r (idx / 2) k

/-- Map each `Move` to its canonical slot `0..11`. -/
def Move.toSlot : Move → Nat
  | .down d => d.val
  | .right d => 4 + d.val
  | .diag d => 8 + d.val

/-- Decoded hint lookup: returns `some (j, p)` when `hint ≠ 0` and `j < numStates`. -/
def hintStep (tree : CertTree) (i : Nat) (m : Move) : Option (Nat × Nat) :=
  let h := tree.getHint certDepth i m.toSlot
  if h == 0 then none
  else
    let j := (h - 1) / 24
    let p := (h - 1) % 24
    if j < numStates then some (j, p) else none

/-- Boolean check that an unpacked state code has all 7 letter slots `≤ 4` (mask slots are
automatically `< 16` / `< 8` from `% 16` / `% 8`). -/
@[inline] def isValidCode (code : Nat) : Bool :=
  let s := unpackSt code
  (s.x0 ≤ 4) && (s.x1 ≤ 4) && (s.x2 ≤ 4) && (s.x3 ≤ 4) &&
  (s.y0 ≤ 4) && (s.y1 ≤ 4) && (s.y2 ≤ 4) && (s.um < 16)

lemma isValidCode_sound {code : Nat} (h : isValidCode code = true) : (unpackSt code).valid := by
  unfold isValidCode at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold RawSt.valid unpackSt
  refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2,
    Nat.mod_lt _ (Nat.zero_lt_succ 15), Nat.mod_lt _ (Nat.zero_lt_succ 7),
    Nat.mod_lt _ (Nat.zero_lt_succ 15), h.2⟩

/-- Check a single transition `(res, hint)` against `tree`, returning `some vj` (or `some 0` for
`none`) on success and `none` on failure. -/
@[inline] def checkOne (tree : CertTree) (res : Option RawSt) (hint : Nat) : Option Nat :=
  if hint == 0 then
    match res with
    | none => some 0
    | some _ => none
  else
    let h := hint - 1
    let j := h / 24
    let p := h % 24
    if j < numStates then
      match res with
      | none => none
      | some s' =>
        let (cj, vj) := tree.getCodeVal certDepth j
        if applyPermCode p (packSt s') == cj then some vj else none
    else none

/-- Full kernel-reducible verification of one leaf `(code, vi, h0..h11)` against `tree`. -/
def checkLeaf (tree : CertTree)
    (code vi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : Nat) : Bool :=
  if !(isValidCode code && decide (certVMin ≤ vi)) then false
  else
    let s := unpackSt code
    match checkOne tree (stepRawSt s (.down 0)) h0,
          checkOne tree (stepRawSt s (.down 1)) h1,
          checkOne tree (stepRawSt s (.down 2)) h2,
          checkOne tree (stepRawSt s (.down 3)) h3,
          checkOne tree (stepRawSt s (.right 0)) h4,
          checkOne tree (stepRawSt s (.right 1)) h5,
          checkOne tree (stepRawSt s (.right 2)) h6,
          checkOne tree (stepRawSt s (.right 3)) h7,
          checkOne tree (stepRawSt s (.diag 0)) h8,
          checkOne tree (stepRawSt s (.diag 1)) h9,
          checkOne tree (stepRawSt s (.diag 2)) h10,
          checkOne tree (stepRawSt s (.diag 3)) h11 with
    | some v0, some v1, some v2, some v3,
      some v4, some v5, some v6, some v7,
      some v8, some v9, some v10, some v11 =>
      let sumB := v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7
      let sumC := v8 + v9 + v10 + v11
      decide (certWB * sumB + certWC * sumC ≤ certWRHS * vi)
    | _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Look up leaf `idx` inside `tree` and run `checkLeaf`. -/
def checkIdxGo (root : CertTree) : Nat → CertTree → Nat → Bool
  | 0, .leaf c v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, _ =>
    checkLeaf root c v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | _ + 1, .leaf c v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, _ =>
    checkLeaf root c v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | 0, .node l _, _ => checkIdxGo root 0 l 0
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then checkIdxGo root d l (idx / 2)
    else checkIdxGo root d r (idx / 2)

/-- Check canonical state `idx` in `tree`. -/
def checkIdx (tree : CertTree) (idx : Nat) : Bool :=
  checkIdxGo tree certDepth tree idx

/-- Check `count` consecutive indices `lo, lo + 1, ..., lo + count - 1`. -/
def checkRange (tree : CertTree) : Nat → Nat → Bool
  | _, 0 => true
  | lo, count + 1 => checkIdx tree lo && checkRange tree (lo + 1) count

lemma checkRange_sound {tree : CertTree} {lo count : Nat}
    (h : checkRange tree lo count = true) :
    ∀ i, lo ≤ i → i < lo + count → checkIdx tree i = true := by
  induction count generalizing lo with
  | zero => intro i h1 h2; omega
  | succ c ih =>
    intro i h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : i = lo
    · subst heq; exact h.1
    · exact ih h.2 i (by omega) (by omega)

/-- `checkIdxGo` agrees with `checkLeaf` evaluated at `getCodeVal` / `getHint`. -/
lemma checkIdxGo_eq (root : CertTree) (d : Nat) (t : CertTree) (idx : Nat) :
    checkIdxGo root d t idx =
      checkLeaf root
        (t.getCodeVal d idx).1 (t.getCodeVal d idx).2
        (t.getHint d idx 0) (t.getHint d idx 1) (t.getHint d idx 2) (t.getHint d idx 3)
        (t.getHint d idx 4) (t.getHint d idx 5) (t.getHint d idx 6) (t.getHint d idx 7)
        (t.getHint d idx 8) (t.getHint d idx 9) (t.getHint d idx 10) (t.getHint d idx 11) := by
  induction d generalizing t idx with
  | zero =>
    induction t generalizing idx with
    | leaf c v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => rfl
    | node l r ihl _ => exact ihl 0
  | succ d ih =>
    cases t with
    | leaf c v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => rfl
    | node l r =>
      unfold checkIdxGo CertTree.getCodeVal CertTree.getHint
      by_cases he : (idx % 2 == 0) = true
      · simp only [he, ↓reduceIte]; exact ih l (idx / 2)
      · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact ih r (idx / 2)

/-- Contribution of move `m` to the Collatz-Wielandt sum from state `i`. -/
def moveVal (tree : CertTree) (i : Nat) (m : Move) : Nat :=
  match hintStep tree i m with
  | none => 0
  | some (j, _) => (tree.getCodeVal certDepth j).2

lemma checkOne_sound {tree : CertTree} {i : Nat} {m : Move} {res : Option RawSt} {v : Nat}
    (h : checkOne tree res (tree.getHint certDepth i m.toSlot) = some v) :
    v = moveVal tree i m ∧
    (∀ s', res = some s' →
      ∃ j p, j < numStates ∧ p < 24 ∧
        hintStep tree i m = some (j, p) ∧
        applyPermCode p (packSt s') = (tree.getCodeVal certDepth j).1) ∧
    (∀ j p, hintStep tree i m = some (j, p) → j < numStates ∧ p < 24) := by
  unfold checkOne at h
  unfold moveVal hintStep
  set hint := tree.getHint certDepth i m.toSlot
  by_cases h0 : (hint == 0) = true
  · simp only [h0, ↓reduceIte] at h ⊢
    cases res with
    | none =>
      simp only [Option.some.injEq] at h
      exact ⟨h.symm, (fun _ hne => by cases hne), (fun _ _ hne => by cases hne)⟩
    | some _ => cases h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    set j := (hint - 1) / 24
    set p := (hint - 1) % 24
    have hp : p < 24 := Nat.mod_lt _ (by omega)
    by_cases hj : j < numStates
    · simp only [hj, ↓reduceIte] at h ⊢
      cases res with
      | none => cases h
      | some s' =>
        dsimp only at h
        split at h
        · rename_i hpeq
          simp only [Option.some.injEq] at h
          simp only [beq_iff_eq] at hpeq
          refine ⟨h.symm, ?_, ?_⟩
          · intro s'' hs''
            simp only [Option.some.injEq] at hs''
            subst hs''
            exact ⟨j, p, hj, hp, rfl, hpeq⟩
          · intro j' p' hjp
            simp only [Option.some.injEq, Prod.mk.injEq] at hjp
            exact ⟨hjp.1 ▸ hj, hjp.2 ▸ hp⟩
        · cases h
    · simp only [hj, ↓reduceIte] at h
      cases h

/-- Semantic certificate specification extracted from `checkIdx tree i = true` for all `i < 7054`. -/
structure CertSpec (tree : CertTree) : Prop where
  start_code : (tree.getCodeVal certDepth 0).1 = packSt startSt
  valid : ∀ i < numStates, (unpackSt (tree.getCodeVal certDepth i).1).valid
  vmin : ∀ i < numStates, certVMin ≤ (tree.getCodeVal certDepth i).2
  hint_bounds : ∀ i < numStates, ∀ m j p, hintStep tree i m = some (j, p) → j < numStates ∧ p < 24
  step_cover : ∀ i < numStates, ∀ m s',
    stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) m = some s' →
    ∃ j p, j < numStates ∧ p < 24 ∧
      hintStep tree i m = some (j, p) ∧
      unpackSt (tree.getCodeVal certDepth j).1 = applyPermSt p s'
  cw_ineq : ∀ i < numStates,
    certWB * (moveVal tree i (.down 0) + moveVal tree i (.down 1) +
              moveVal tree i (.down 2) + moveVal tree i (.down 3) +
              moveVal tree i (.right 0) + moveVal tree i (.right 1) +
              moveVal tree i (.right 2) + moveVal tree i (.right 3)) +
    certWC * (moveVal tree i (.diag 0) + moveVal tree i (.diag 1) +
              moveVal tree i (.diag 2) + moveVal tree i (.diag 3)) ≤
    certWRHS * (tree.getCodeVal certDepth i).2

/-- Extract `CertSpec tree` from `startCode` and `∀ i < numStates, checkIdx tree i = true`. -/
theorem certSpec_of_checkIdx {tree : CertTree}
    (hstart : (tree.getCodeVal certDepth 0).1 = packSt startSt)
    (hall : ∀ i < numStates, checkIdx tree i = true) :
    CertSpec tree := by
  have hleaf : ∀ i < numStates,
      checkLeaf tree
        (tree.getCodeVal certDepth i).1 (tree.getCodeVal certDepth i).2
        (tree.getHint certDepth i 0) (tree.getHint certDepth i 1)
        (tree.getHint certDepth i 2) (tree.getHint certDepth i 3)
        (tree.getHint certDepth i 4) (tree.getHint certDepth i 5)
        (tree.getHint certDepth i 6) (tree.getHint certDepth i 7)
        (tree.getHint certDepth i 8) (tree.getHint certDepth i 9)
        (tree.getHint certDepth i 10) (tree.getHint certDepth i 11) = true := by
    intro i hi
    have h := hall i hi
    unfold checkIdx at h
    rwa [checkIdxGo_eq] at h
  have hvalid : ∀ i < numStates, (unpackSt (tree.getCodeVal certDepth i).1).valid := by
    intro i hi
    have h := hleaf i hi
    unfold checkLeaf at h
    by_cases hv : (isValidCode (tree.getCodeVal certDepth i).1 &&
        decide (certVMin ≤ (tree.getCodeVal certDepth i).2)) = true
    · simp only [Bool.and_eq_true] at hv
      exact isValidCode_sound hv.1
    · simp only [hv, Bool.not_false, ↓reduceIte] at h
      cases h
  have hvmin : ∀ i < numStates, certVMin ≤ (tree.getCodeVal certDepth i).2 := by
    intro i hi
    have h := hleaf i hi
    unfold checkLeaf at h
    by_cases hv : (isValidCode (tree.getCodeVal certDepth i).1 &&
        decide (certVMin ≤ (tree.getCodeVal certDepth i).2)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.2
    · simp only [hv, Bool.not_false, ↓reduceIte] at h
      cases h
  have hmoves : ∀ i < numStates,
      (∀ m, ∃ v, checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) m)
          (tree.getHint certDepth i m.toSlot) = some v) ∧
      certWB * (moveVal tree i (.down 0) + moveVal tree i (.down 1) +
                moveVal tree i (.down 2) + moveVal tree i (.down 3) +
                moveVal tree i (.right 0) + moveVal tree i (.right 1) +
                moveVal tree i (.right 2) + moveVal tree i (.right 3)) +
      certWC * (moveVal tree i (.diag 0) + moveVal tree i (.diag 1) +
                moveVal tree i (.diag 2) + moveVal tree i (.diag 3)) ≤
      certWRHS * (tree.getCodeVal certDepth i).2 := by
    intro i hi
    have h := hleaf i hi
    unfold checkLeaf at h
    have hv : (isValidCode (tree.getCodeVal certDepth i).1 &&
        decide (certVMin ≤ (tree.getCodeVal certDepth i).2)) = true := by
      cases hb : (isValidCode (tree.getCodeVal certDepth i).1 &&
          decide (certVMin ≤ (tree.getCodeVal certDepth i).2))
      · simp only [hb, Bool.not_false, ↓reduceIte] at h
        cases h
      · rfl
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h0 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.down 0)) (tree.getHint certDepth i 0) with
    | none => simp [h0] at h
    | some v0 =>
    cases h1 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.down 1)) (tree.getHint certDepth i 1) with
    | none => simp [h0, h1] at h
    | some v1 =>
    cases h2 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.down 2)) (tree.getHint certDepth i 2) with
    | none => simp [h0, h1, h2] at h
    | some v2 =>
    cases h3 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.down 3)) (tree.getHint certDepth i 3) with
    | none => simp [h0, h1, h2, h3] at h
    | some v3 =>
    cases h4 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.right 0)) (tree.getHint certDepth i 4) with
    | none => simp [h0, h1, h2, h3, h4] at h
    | some v4 =>
    cases h5 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.right 1)) (tree.getHint certDepth i 5) with
    | none => simp [h0, h1, h2, h3, h4, h5] at h
    | some v5 =>
    cases h6 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.right 2)) (tree.getHint certDepth i 6) with
    | none => simp [h0, h1, h2, h3, h4, h5, h6] at h
    | some v6 =>
    cases h7 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.right 3)) (tree.getHint certDepth i 7) with
    | none => simp [h0, h1, h2, h3, h4, h5, h6, h7] at h
    | some v7 =>
    cases h8 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.diag 0)) (tree.getHint certDepth i 8) with
    | none => simp [h0, h1, h2, h3, h4, h5, h6, h7, h8] at h
    | some v8 =>
    cases h9 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.diag 1)) (tree.getHint certDepth i 9) with
    | none => simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    | some v9 =>
    cases h10 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.diag 2)) (tree.getHint certDepth i 10) with
    | none => simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at h
    | some v10 =>
    cases h11 : checkOne tree (stepRawSt (unpackSt (tree.getCodeVal certDepth i).1) (.diag 3)) (tree.getHint certDepth i 11) with
    | none => simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
    | some v11 =>
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, decide_eq_true_eq] at h
    have e0 := (checkOne_sound (m := .down 0) h0).1
    have e1 := (checkOne_sound (m := .down 1) h1).1
    have e2 := (checkOne_sound (m := .down 2) h2).1
    have e3 := (checkOne_sound (m := .down 3) h3).1
    have e4 := (checkOne_sound (m := .right 0) h4).1
    have e5 := (checkOne_sound (m := .right 1) h5).1
    have e6 := (checkOne_sound (m := .right 2) h6).1
    have e7 := (checkOne_sound (m := .right 3) h7).1
    have e8 := (checkOne_sound (m := .diag 0) h8).1
    have e9 := (checkOne_sound (m := .diag 1) h9).1
    have e10 := (checkOne_sound (m := .diag 2) h10).1
    have e11 := (checkOne_sound (m := .diag 3) h11).1
    refine ⟨?_, by rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11]; exact h⟩
    intro m
    match m with
    | .down ⟨0, _⟩ => exact ⟨v0, h0⟩
    | .down ⟨1, _⟩ => exact ⟨v1, h1⟩
    | .down ⟨2, _⟩ => exact ⟨v2, h2⟩
    | .down ⟨3, _⟩ => exact ⟨v3, h3⟩
    | .right ⟨0, _⟩ => exact ⟨v4, h4⟩
    | .right ⟨1, _⟩ => exact ⟨v5, h5⟩
    | .right ⟨2, _⟩ => exact ⟨v6, h6⟩
    | .right ⟨3, _⟩ => exact ⟨v7, h7⟩
    | .diag ⟨0, _⟩ => exact ⟨v8, h8⟩
    | .diag ⟨1, _⟩ => exact ⟨v9, h9⟩
    | .diag ⟨2, _⟩ => exact ⟨v10, h10⟩
    | .diag ⟨3, _⟩ => exact ⟨v11, h11⟩
  refine {
    start_code := hstart
    valid := hvalid
    vmin := hvmin
    hint_bounds := by
      intro i hi m j p hjp
      obtain ⟨v, hv⟩ := (hmoves i hi).1 m
      exact (checkOne_sound hv).2.2 j p hjp
    step_cover := by
      intro i hi m s' hstep
      obtain ⟨v, hv⟩ := (hmoves i hi).1 m
      obtain ⟨j, p, hj, hp, hjp, hcode⟩ := (checkOne_sound hv).2.1 s' hstep
      have hs' : s'.valid := stepRawSt_valid (hvalid i hi) hstep
      have hps' : (applyPermSt p s').valid := applyPermSt_valid hp hs'
      have hpack : applyPermCode p (packSt s') = packSt (applyPermSt p s') :=
        applyPermCode_packSt hs'
      have hunp : unpackSt (tree.getCodeVal certDepth j).1 = applyPermSt p s' := by
        rw [← hcode, hpack, unpackSt_packSt hps']
      exact ⟨j, p, hj, hp, hjp, hunp⟩
    cw_ineq := fun i hi => (hmoves i hi).2
  }

/-- Composition of two permutations in `S_4` (`0..23`): `permFun (permComp q p) c = permFun q (permFun p c)`. -/
def findPerm (a b c : Nat) : Nat :=
  match a, b, c with
  | 0, 1, 2 => 0  | 0, 1, 3 => 1  | 0, 2, 1 => 2  | 0, 2, 3 => 3  | 0, 3, 1 => 4  | 0, 3, 2 => 5
  | 1, 0, 2 => 6  | 1, 0, 3 => 7  | 1, 2, 0 => 8  | 1, 2, 3 => 9  | 1, 3, 0 => 10 | 1, 3, 2 => 11
  | 2, 0, 1 => 12 | 2, 0, 3 => 13 | 2, 1, 0 => 14 | 2, 1, 3 => 15 | 2, 3, 0 => 16 | 2, 3, 1 => 17
  | 3, 0, 1 => 18 | 3, 0, 2 => 19 | 3, 1, 0 => 20 | 3, 1, 2 => 21 | 3, 2, 0 => 22 | 3, 2, 1 => 23
  | _, _, _ => 0

def permComp (q p : Nat) : Nat :=
  findPerm (permFun q (permFun p 0)) (permFun q (permFun p 1)) (permFun q (permFun p 2))

lemma permComp_lt_24 {q p : Nat} (hq : q < 24) (hp : p < 24) : permComp q p < 24 := by
  have h : ∀ q p : Fin 24, permComp q.val p.val < 24 := by decide
  exact h ⟨q, hq⟩ ⟨p, hp⟩

lemma permFun_permComp {q p c : Nat} (hq : q < 24) (hp : p < 24) (hc : c ≤ 4) :
    permFun (permComp q p) c = permFun q (permFun p c) := by
  have h : ∀ q p : Fin 24, ∀ c : Fin 5, permFun (permComp q.val p.val) c.val = permFun q.val (permFun p.val c.val) := by decide
  exact h ⟨q, hq⟩ ⟨p, hp⟩ ⟨c, Nat.lt_succ_of_le hc⟩

lemma mask4_ext {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : ∀ d : Fin 4, getBit4 a d.val = getBit4 b d.val) : a = b := by
  have hdec : ∀ a b : Fin 16, (∀ d : Fin 4, getBit4 a.val d.val = getBit4 b.val d.val) → a = b := by decide
  exact congrArg Fin.val (hdec ⟨a, ha⟩ ⟨b, hb⟩ h)

lemma permMask4_permComp {q p m : Nat} (hq : q < 24) (hp : p < 24) (hm : m < 16) :
    permMask4 (permComp q p) m = permMask4 q (permMask4 p m) := by
  have hqp : permComp q p < 24 := permComp_lt_24 hq hp
  apply mask4_ext (permMask4_lt_16 _ _) (permMask4_lt_16 _ _)
  intro c
  have hinvq_lt : permInv q c.val < 4 := by
    have h := permFun_lt_four hq c.isLt
    have hdec : ∀ q : Fin 24, ∀ c : Fin 4, permInv q.val c.val < 4 := by decide
    exact hdec ⟨q, hq⟩ c
  have hinvp_lt : permInv p (permInv q c.val) < 4 := by
    have hdec : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val c.val < 4 := by decide
    exact hdec ⟨p, hp⟩ ⟨permInv q c.val, hinvq_lt⟩
  set d := permInv p (permInv q c.val)
  have hfp : permFun p d = permInv q c.val := permFun_permInv hp hinvq_lt
  have hfq : permFun q (permInv q c.val) = c.val := permFun_permInv hq c.isLt
  have hfqp : permFun (permComp q p) d = c.val := by
    rw [permFun_permComp hq hp (Nat.le_of_lt hinvp_lt), hfp, hfq]
  have h1 := getBit4_permMask4 hqp hm hinvp_lt
  rw [hfqp] at h1
  have h2 := getBit4_permMask4 hq (permMask4_lt_16 p m) hinvq_lt
  rw [hfq] at h2
  have h3 := getBit4_permMask4 hp hm hinvp_lt
  rw [hfp] at h3
  rw [h1, h2, h3]

lemma applyPermSt_comp {q p : Nat} {s : RawSt} (hq : q < 24) (hp : p < 24) (hs : s.valid) :
    applyPermSt (permComp q p) s = applyPermSt q (applyPermSt p s) := by
  unfold applyPermSt
  congr 1
  · exact permFun_permComp hq hp hs.1
  · exact permFun_permComp hq hp hs.2.1
  · exact permFun_permComp hq hp hs.2.2.1
  · exact permFun_permComp hq hp hs.2.2.2.1
  · exact permFun_permComp hq hp hs.2.2.2.2.1
  · exact permFun_permComp hq hp hs.2.2.2.2.2.1
  · exact permFun_permComp hq hp hs.2.2.2.2.2.2.1
  · exact permMask4_permComp hq hp hs.2.2.2.2.2.2.2.2.2.1
  · exact permMask4_permComp hq hp hs.2.2.2.2.2.2.2.2.2.2

lemma applyPermSt_zero {s : RawSt} (hs : s.valid) : applyPermSt 0 s = s := by
  cases s with
  | mk x0 x1 x2 x3 y0 y1 y2 dxm dym vm um =>
    have hf : ∀ c : Fin 5, permFun 0 c.val = c.val := by decide
    have hm : ∀ m : Fin 16, permMask4 0 m.val = m.val := by decide
    unfold applyPermSt
    simp only [hf ⟨x0, Nat.lt_succ_of_le hs.1⟩, hf ⟨x1, Nat.lt_succ_of_le hs.2.1⟩,
      hf ⟨x2, Nat.lt_succ_of_le hs.2.2.1⟩, hf ⟨x3, Nat.lt_succ_of_le hs.2.2.2.1⟩,
      hf ⟨y0, Nat.lt_succ_of_le hs.2.2.2.2.1⟩, hf ⟨y1, Nat.lt_succ_of_le hs.2.2.2.2.2.1⟩,
      hf ⟨y2, Nat.lt_succ_of_le hs.2.2.2.2.2.2.1⟩,
      hm ⟨vm, hs.2.2.2.2.2.2.2.2.2.1⟩, hm ⟨um, hs.2.2.2.2.2.2.2.2.2.2⟩]

end ChvatalSankoff31b

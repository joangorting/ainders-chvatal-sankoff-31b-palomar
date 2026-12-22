module

public import ChvatalSankoff31b.Fekete
public import ChvatalSankoff31b.Covering
public import ChvatalSankoff31b.CertCore
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ChvatalSankoff31b

open Finset BigOperators Filter
open scoped Topology

/-! ### Section 1: Finite Enumeration of `Move` and Character Costs -/

def moveToFin12 : Move → Fin 12
  | .down d => ⟨d.val, by omega⟩
  | .right d => ⟨4 + d.val, by omega⟩
  | .diag d => ⟨8 + d.val, by omega⟩

def fin12ToMove (k : Fin 12) : Move :=
  match k.val with
  | 0 => .down 0 | 1 => .down 1 | 2 => .down 2 | 3 => .down 3
  | 4 => .right 0 | 5 => .right 1 | 6 => .right 2 | 7 => .right 3
  | 8 => .diag 0 | 9 => .diag 1 | 10 => .diag 2 | _ => .diag 3

def equivMoveFin12 : Move ≃ Fin 12 where
  toFun := moveToFin12
  invFun := fin12ToMove
  left_inv m := by
    cases m with
    | down d =>
      match d with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | right d =>
      match d with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | diag d =>
      match d with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  right_inv k := by
    fin_cases k <;> rfl

instance : Fintype Move := Fintype.ofEquiv (Fin 12) equivMoveFin12.symm

lemma sum_move (f : Move → ℝ) :
    ∑ m : Move, f m =
      f (.down 0) + f (.down 1) + f (.down 2) + f (.down 3) +
      f (.right 0) + f (.right 1) + f (.right 2) + f (.right 3) +
      f (.diag 0) + f (.diag 1) + f (.diag 2) + f (.diag 3) := by
  have h := Fintype.sum_equiv equivMoveFin12 f (fun k => f (fin12ToMove k)) (fun m =>
    congrArg f (equivMoveFin12.left_inv m).symm)
  rw [h]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f (.down 0) + (f (.down 1) + (f (.down 2) + (f (.down 3) +
    (f (.right 0) + (f (.right 1) + (f (.right 2) + (f (.right 3) +
    (f (.diag 0) + (f (.diag 1) + (f (.diag 2) + f (.diag 3))))))))))) = _
  ring

lemma totalCharCost_eq_movesToXY_len (ms : List Move) :
    totalCharCost ms = (movesToXY ms).1.length + (movesToXY ms).2.length := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp [totalCharCost, Move.charCost, movesToXY] <;> omega

lemma length_le_totalCharCost (ms : List Move) : ms.length ≤ totalCharCost ms := by
  induction ms with
  | nil => simp [totalCharCost]
  | cons m rest ih =>
    cases m <;> simp [totalCharCost, Move.charCost] <;> omega

/-! ### Section 2: Indexed Hint Execution, Lifting & Deterministic Prefix Replay -/

/-- Execute the certified hint table along a sequence of canonical moves. -/
def runHint (tree : CertTree) : Nat → List Move → Option Nat
  | i, [] => some i
  | i, m :: ms =>
    match hintStep tree i m with
    | none => none
    | some (j, _) => runHint tree j ms

/-- Deterministically reconstruct the original `(X, Y)` prefixes from a canonical move sequence
by tracking the accumulated `S_4` permutation `p` and inverting each canonical letter. -/
def replayCanon (tree : CertTree) : Nat → Nat → List Move → Option (List (Fin 4) × List (Fin 4))
  | _, _, [] => some ([], [])
  | i, p, m :: ms =>
    match hintStep tree i m with
    | none => none
    | some (j, q) =>
      match replayCanon tree j (permComp q p) ms with
      | none => none
      | some (xs, ys) =>
        match m with
        | .down d => some (permFinInv p d :: xs, ys)
        | .right d => some (xs, permFinInv p d :: ys)
        | .diag d => some (permFinInv p d :: xs, permFinInv p d :: ys)

/-- Every raw accepted walk `runRawSt s ms = some sEnd` lifts to an accepted canonical walk
`canonMs` of the same length, diagonal count, and character cost, whose deterministic replay
recovers `movesToXY ms` identically. -/
lemma lift_raw_walk {tree : CertTree} (hcert : CertSpec tree)
    {ms : List Move} {i p : Nat} {s sEnd : RawSt}
    (hi : i < numStates) (hp : p < 24) (hs : s.valid)
    (heq : unpackSt (tree.getCodeVal certDepth i).1 = applyPermSt p s)
    (hrun : runRawSt s ms = some sEnd) :
    ∃ (canonMs : List Move) (jEnd : Nat),
      jEnd < numStates ∧
      canonMs.length = ms.length ∧
      countDiags canonMs = countDiags ms ∧
      totalCharCost canonMs = totalCharCost ms ∧
      runHint tree i canonMs = some jEnd ∧
      replayCanon tree i p canonMs = some (movesToXY ms) := by
  induction ms generalizing i p s with
  | nil =>
    exact ⟨[], i, hi, rfl, rfl, rfl, rfl, rfl⟩
  | cons m rest ih =>
    unfold runRawSt at hrun
    cases hstep : stepRawSt s m with
    | none => simp [hstep] at hrun
    | some s₁ =>
      simp only [hstep] at hrun
      have hs₁ : s₁.valid := stepRawSt_valid hs hstep
      have hperm : stepRawSt (applyPermSt p s) (applyPermMove p m) = some (applyPermSt p s₁) := by
        rw [stepRawSt_perm hp hs, hstep]; rfl
      rw [← heq] at hperm
      obtain ⟨j, q, hj, hq, hhint, hj_eq⟩ := hcert.step_cover i hi (applyPermMove p m) (applyPermSt p s₁) hperm
      have hcomp : unpackSt (tree.getCodeVal certDepth j).1 = applyPermSt (permComp q p) s₁ := by
        rw [hj_eq, applyPermSt_comp hq hp hs₁]
      obtain ⟨canonRest, jEnd, hjEnd, hlen, hdiag, hchar, hrunR, hrepR⟩ :=
        ih hj (permComp_lt_24 hq hp) hs₁ hcomp hrun
      refine ⟨applyPermMove p m :: canonRest, jEnd, hjEnd, by simp [hlen], ?_, ?_, ?_, ?_⟩
      · cases m <;> simp [applyPermMove, countDiags, hdiag]
      · cases m <;> simp [applyPermMove, totalCharCost, Move.charCost, hchar]
      · simp only [runHint, hhint, hrunR]
      · cases m with
        | down d =>
          simp only [applyPermMove] at hhint
          simp only [replayCanon, applyPermMove, hhint, hrepR, permFinInv_permFin hp d, movesToXY]
        | right d =>
          simp only [applyPermMove] at hhint
          simp only [replayCanon, applyPermMove, hhint, hrepR, permFinInv_permFin hp d, movesToXY]
        | diag d =>
          simp only [applyPermMove] at hhint
          simp only [replayCanon, applyPermMove, hhint, hrepR, permFinInv_permFin hp d, movesToXY]

/-- Combining `Covering.exists_accepted_raw_path` with `lift_raw_walk` at `i = 0, p = 0`. -/
lemma exists_canon_walk_for_pair {tree : CertTree} (hcert : CertSpec tree)
    {X Y : List (Fin 4)} {ℓ : Nat} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ lcsLen X Y) :
    ∃ (canonMs : List Move) (jEnd : Nat),
      jEnd < numStates ∧
      countDiags canonMs = ℓ ∧
      totalCharCost canonMs ≤ X.length + Y.length ∧
      canonMs.length ≤ X.length + Y.length ∧
      runHint tree 0 canonMs = some jEnd ∧
      ∃ px py : List (Fin 4),
        replayCanon tree 0 0 canonMs = some (px, py) ∧
        px.length ≤ X.length ∧
        py.length ≤ Y.length ∧
        px.length + py.length = totalCharCost canonMs ∧
        X.take px.length = px ∧
        Y.take py.length = py := by
  obtain ⟨ms, sEnd, hrun, hdiags, hlenX, hlenY, htakeX, htakeY⟩ :=
    exists_accepted_raw_path hℓ1 hℓ
  have hstart_eq : unpackSt (tree.getCodeVal certDepth 0).1 = applyPermSt 0 startSt := by
    rw [hcert.start_code, unpackSt_packSt startSt_valid, applyPermSt_zero startSt_valid]
  obtain ⟨canonMs, jEnd, hjEnd, hlen, hcd, hcc, hrh, hrep⟩ :=
    lift_raw_walk hcert (by decide : 0 < numStates) (by decide : 0 < 24)
      startSt_valid hstart_eq hrun
  have hcc_eq : totalCharCost canonMs = (movesToXY ms).1.length + (movesToXY ms).2.length := by
    rw [hcc, totalCharCost_eq_movesToXY_len]
  have hlen_le : canonMs.length ≤ X.length + Y.length := by
    have := length_le_totalCharCost canonMs; omega
  exact ⟨canonMs, jEnd, hjEnd, by omega, by omega, hlen_le, hrh,
    (movesToXY ms).1, (movesToXY ms).2, hrep, hlenX, hlenY, hcc_eq.symm, htakeX, htakeY⟩

lemma runHint_lt_numStates {tree : CertTree} (hcert : CertSpec tree)
    {ms : List Move} {i jEnd : Nat} (hi : i < numStates) (h : runHint tree i ms = some jEnd) :
    jEnd < numStates := by
  induction ms generalizing i with
  | nil =>
    simp only [runHint, Option.some.injEq] at h
    exact h ▸ hi
  | cons m rest ih =>
    unfold runHint at h
    cases hstep : hintStep tree i m with
    | none => simp [hstep] at h
    | some jp =>
      simp only [hstep] at h
      exact ih (hcert.hint_bounds i hi m jp.1 jp.2 hstep).1 h

/-! ### Section 3: Collatz–Wielandt Weighted Path Sum Bound -/

/-- Exact rational parameters in `ℝ`. -/
noncomputable def zR : ℝ := (137 : ℝ) / 1000
noncomputable def lamR : ℝ := (1756329 : ℝ) / 10000000

lemma zR_pos : 0 < zR := by unfold zR; norm_num
lemma lamR_pos : 0 < lamR := by unfold lamR; norm_num
lemma lamR_le_one : lamR ≤ 1 := by unfold lamR; norm_num
lemma four_zR_pos : 0 < 4 * zR := by unfold zR; norm_num
lemma four_zR_le_one : 4 * zR ≤ 1 := by unfold zR; norm_num

/-- Single-step weight: `z` for `down`/`right`, `z^2 / λ` for `diag`. -/
noncomputable def stepWeight : Move → ℝ
  | .down _ => zR
  | .right _ => zR
  | .diag _ => zR ^ 2 / lamR

lemma stepWeight_nonneg (m : Move) : 0 ≤ stepWeight m := by
  cases m <;> unfold stepWeight zR lamR <;> positivity

/-- Path weight `z^(totalCharCost ms) / λ^(countDiags ms)`. -/
noncomputable def pathWeight (ms : List Move) : ℝ :=
  zR ^ (totalCharCost ms) / lamR ^ (countDiags ms)

lemma pathWeight_nil : pathWeight [] = 1 := by
  simp [pathWeight, totalCharCost, countDiags]

lemma pathWeight_cons (m : Move) (ms : List Move) :
    pathWeight (m :: ms) = stepWeight m * pathWeight ms := by
  have hz : zR ≠ 0 := ne_of_gt zR_pos
  have hl : lamR ≠ 0 := ne_of_gt lamR_pos
  cases m with
  | down d =>
    simp only [pathWeight, stepWeight, totalCharCost, Move.charCost, countDiags, pow_add, pow_one]
    field_simp
  | right d =>
    simp only [pathWeight, stepWeight, totalCharCost, Move.charCost, countDiags, pow_add, pow_one]
    field_simp
  | diag d =>
    simp only [pathWeight, stepWeight, totalCharCost, Move.charCost, countDiags, pow_add, pow_one]
    field_simp

lemma pathWeight_nonneg (ms : List Move) : 0 ≤ pathWeight ms := by
  unfold pathWeight
  exact div_nonneg (pow_nonneg (le_of_lt zR_pos) _) (pow_nonneg (le_of_lt lamR_pos) _)

/-- Helper: value contributed by move `m` from state `i` in `ℝ`. -/
noncomputable def moveValR (tree : CertTree) (i : Nat) (m : Move) : ℝ :=
  match hintStep tree i m with
  | none => 0
  | some (j, _) => ((tree.getCodeVal certDepth j).2 : ℝ)

lemma moveValR_eq (tree : CertTree) (i : Nat) (m : Move) :
    moveValR tree i m = (moveVal tree i m : ℝ) := by
  unfold moveValR moveVal
  cases hintStep tree i m <;> simp

/-- One-step Collatz–Wielandt inequality in `ℝ`, directly from `hcert.cw_ineq`. -/
lemma cw_one_step {tree : CertTree} (hcert : CertSpec tree) {i : Nat} (hi : i < numStates) :
    ∑ m : Move,
      (match hintStep tree i m with
       | none => (0 : ℝ)
       | some (j, _) => stepWeight m * ((tree.getCodeVal certDepth j).2 : ℝ)) ≤
    ((tree.getCodeVal certDepth i).2 : ℝ) := by
  have hcw : ((certWB * (moveVal tree i (.down 0) + moveVal tree i (.down 1) +
                         moveVal tree i (.down 2) + moveVal tree i (.down 3) +
                         moveVal tree i (.right 0) + moveVal tree i (.right 1) +
                         moveVal tree i (.right 2) + moveVal tree i (.right 3)) +
               certWC * (moveVal tree i (.diag 0) + moveVal tree i (.diag 1) +
                         moveVal tree i (.diag 2) + moveVal tree i (.diag 3)) : ℕ) : ℝ) ≤
             ((certWRHS * (tree.getCodeVal certDepth i).2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hcert.cw_ineq i hi)
  have hterm : ∀ m : Move,
      (match hintStep tree i m with
       | none => (0 : ℝ)
       | some (j, _) => stepWeight m * ((tree.getCodeVal certDepth j).2 : ℝ)) =
      stepWeight m * (moveVal tree i m : ℝ) := by
    intro m
    rw [← moveValR_eq]
    unfold moveValR
    cases hintStep tree i m <;> simp
  simp_rw [hterm]
  rw [sum_move]
  simp only [stepWeight]
  unfold certWB certWC certWRHS at hcw
  push_cast at hcw
  unfold zR lamR
  have hpos : (0 : ℝ) < 1756329000 := by norm_num
  rw [← mul_le_mul_iff_right₀ hpos]
  have heq :
      (137 / 1000 * (moveVal tree i (.down 0) : ℝ) + 137 / 1000 * (moveVal tree i (.down 1) : ℝ) +
       137 / 1000 * (moveVal tree i (.down 2) : ℝ) + 137 / 1000 * (moveVal tree i (.down 3) : ℝ) +
       137 / 1000 * (moveVal tree i (.right 0) : ℝ) + 137 / 1000 * (moveVal tree i (.right 1) : ℝ) +
       137 / 1000 * (moveVal tree i (.right 2) : ℝ) + 137 / 1000 * (moveVal tree i (.right 3) : ℝ) +
       (137 / 1000) ^ 2 / (1756329 / 10000000) * (moveVal tree i (.diag 0) : ℝ) +
       (137 / 1000) ^ 2 / (1756329 / 10000000) * (moveVal tree i (.diag 1) : ℝ) +
       (137 / 1000) ^ 2 / (1756329 / 10000000) * (moveVal tree i (.diag 2) : ℝ) +
       (137 / 1000) ^ 2 / (1756329 / 10000000) * (moveVal tree i (.diag 3) : ℝ)) * 1756329000 =
      240617073 * ((moveVal tree i (.down 0) : ℝ) + (moveVal tree i (.down 1) : ℝ) +
        (moveVal tree i (.down 2) : ℝ) + (moveVal tree i (.down 3) : ℝ) +
        (moveVal tree i (.right 0) : ℝ) + (moveVal tree i (.right 1) : ℝ) +
        (moveVal tree i (.right 2) : ℝ) + (moveVal tree i (.right 3) : ℝ)) +
      187690000 * ((moveVal tree i (.diag 0) : ℝ) + (moveVal tree i (.diag 1) : ℝ) +
        (moveVal tree i (.diag 2) : ℝ) + (moveVal tree i (.diag 3) : ℝ)) := by ring
  rw [mul_comm (1756329000 : ℝ), heq]
  exact hcw

/-- Induction on `k`: weighted sum of all `k`-step accepted paths from state `i` is `≤ V_i`. -/
lemma cw_k_steps {tree : CertTree} (hcert : CertSpec tree) (k : Nat) :
    ∀ i < numStates,
      ∑ w : Fin k → Move,
        (match runHint tree i (List.ofFn w) with
         | none => (0 : ℝ)
         | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) ≤
      ((tree.getCodeVal certDepth i).2 : ℝ) := by
  induction k with
  | zero =>
    intro i _
    have huniq : ∀ w : Fin 0 → Move, w = Fin.elim0 := fun w => funext (fun x => Fin.elim0 x)
    rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Move) (fun w hw => absurd (huniq w) hw)]
    simp [runHint, pathWeight_nil]
  | succ k ih =>
    intro i hi
    let e : (Move × (Fin k → Move)) ≃ (Fin (k + 1) → Move) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨m, rest⟩ => by ext <;> simp
        right_inv := fun f => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    have hsum_e : ∑ p : Move × (Fin k → Move),
        (match runHint tree i (List.ofFn (Fin.cons p.1 p.2)) with
         | none => (0 : ℝ)
         | some jEnd => pathWeight (List.ofFn (Fin.cons p.1 p.2)) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) =
      ∑ w : Fin (k + 1) → Move,
        (match runHint tree i (List.ofFn w) with
         | none => (0 : ℝ)
         | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [← hsum_e]
    rw [Fintype.sum_prod_type]
    have hstep_le : ∀ m : Move,
        ∑ rest : Fin k → Move,
          (match runHint tree i (List.ofFn (Fin.cons m rest)) with
           | none => (0 : ℝ)
           | some jEnd => pathWeight (List.ofFn (Fin.cons m rest)) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) ≤
        (match hintStep tree i m with
         | none => (0 : ℝ)
         | some (j, _) => stepWeight m * ((tree.getCodeVal certDepth j).2 : ℝ)) := by
      intro m
      have hof : ∀ rest : Fin k → Move, List.ofFn (Fin.cons m rest) = m :: List.ofFn rest := by
        intro rest
        rw [List.ofFn_succ]
        simp
      simp_rw [hof]
      cases hhm : hintStep tree i m with
      | none =>
        simp [runHint, hhm]
      | some jp =>
        rcases jp with ⟨j, p⟩
        have hj : j < numStates := (hcert.hint_bounds i hi m j p hhm).1
        have hrew : ∀ rest : Fin k → Move,
            (match runHint tree i (m :: List.ofFn rest) with
             | none => (0 : ℝ)
             | some jEnd => pathWeight (m :: List.ofFn rest) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) =
            stepWeight m *
              (match runHint tree j (List.ofFn rest) with
               | none => (0 : ℝ)
               | some jEnd => pathWeight (List.ofFn rest) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) := by
          intro rest
          simp only [runHint, hhm, pathWeight_cons]
          cases runHint tree j (List.ofFn rest) with
          | none => ring
          | some jEnd => ring
        simp_rw [hrew]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih j hj) (stepWeight_nonneg m)
    exact (Finset.sum_le_sum (fun m _ => hstep_le m)).trans (cw_one_step hcert hi)

/-! ### Section 4: Prefix Counting and Union Bound -/

/-- The set of `n`-letter strings matching a given prefix `p` has cardinality at most `4^(n - p.length)`. -/
lemma card_filter_take_le (n : Nat) (p : List (Fin 4)) (hp : p.length ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Fin 4 => (List.ofFn x).take p.length = p)).card ≤
      4 ^ (n - p.length) := by
  let S := Finset.univ.filter (fun x : Fin n → Fin 4 => (List.ofFn x).take p.length = p)
  let tailMap : (Fin n → Fin 4) → (Fin (n - p.length) → Fin 4) :=
    fun x i => x ⟨p.length + i.val, by omega⟩
  have hinj : Set.InjOn tailMap (S : Set (Fin n → Fin 4)) := by
    intro x₁ hx₁ x₂ hx₂ htail
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    funext j
    by_cases hj : j.val < p.length
    · have h1 : ((List.ofFn x₁).take p.length)[j.val]'(by simp; omega) = x₁ j := by
        simp [List.getElem_take]
      have h2 : ((List.ofFn x₂).take p.length)[j.val]'(by simp; omega) = x₂ j := by
        simp [List.getElem_take]
      rw [← h1, ← h2]
      have hheq : (List.ofFn x₁).take p.length = (List.ofFn x₂).take p.length := hx₁.trans hx₂.symm
      congr 1
    · have hsub : j.val - p.length < n - p.length := by omega
      have ht := congrFun htail ⟨j.val - p.length, hsub⟩
      simp only [tailMap] at ht
      have hidx : (⟨p.length + (j.val - p.length), by omega⟩ : Fin n) = j := by
        ext; dsimp; omega
      simpa [hidx] using ht
  have hcard := Finset.card_le_card_of_injOn tailMap (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard

/-- Pairs `(x, y)` of length-`n` strings whose prefixes match `opt : Option (List (Fin 4) × List (Fin 4))`. -/
def matchPairs (n : Nat) : Option (List (Fin 4) × List (Fin 4)) →
    Finset ((Fin n → Fin 4) × (Fin n → Fin 4))
  | none => ∅
  | some (px, py) =>
    if px.length ≤ n ∧ py.length ≤ n then
      (Finset.univ.filter (fun x : Fin n → Fin 4 => (List.ofFn x).take px.length = px)) ×ˢ
      (Finset.univ.filter (fun y : Fin n → Fin 4 => (List.ofFn y).take py.length = py))
    else ∅

lemma card_matchPairs_le (n : Nat) (px py : List (Fin 4)) (hx : px.length ≤ n) (hy : py.length ≤ n) :
    (matchPairs n (some (px, py))).card ≤ 4 ^ (2 * n - (px.length + py.length)) := by
  simp only [matchPairs, hx, hy, and_self, ↓reduceIte, Finset.card_product]
  have h1 := card_filter_take_le n px hx
  have h2 := card_filter_take_le n py hy
  have hmul : 4 ^ (n - px.length) * 4 ^ (n - py.length) = 4 ^ (2 * n - (px.length + py.length)) := by
    rw [← pow_add]; congr 1; omega
  rw [← hmul]
  exact Nat.mul_le_mul h1 h2

/-- Length invariant of `replayCanon`: whenever `replayCanon` succeeds, `px.length + py.length = totalCharCost ms`. -/
lemma replayCanon_len {tree : CertTree} {i p : Nat} {ms : List Move} {px py : List (Fin 4)}
    (h : replayCanon tree i p ms = some (px, py)) :
    px.length + py.length = totalCharCost ms := by
  induction ms generalizing i p px py with
  | nil =>
    simp only [replayCanon, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons m rest ih =>
    unfold replayCanon at h
    cases hstep : hintStep tree i m with
    | none => simp [hstep] at h
    | some jq =>
      simp only [hstep] at h
      cases hrec : replayCanon tree jq.1 (permComp jq.2 p) rest with
      | none => simp [hrec] at h
      | some xy =>
        simp only [hrec] at h
        have hlen := ih hrec
        cases m with
        | down d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [totalCharCost, Move.charCost]; omega
        | right d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [totalCharCost, Move.charCost]; omega
        | diag d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [totalCharCost, Move.charCost]; omega

/-- Tail probability bound for `lcsLen ≥ ℓ` (`1 ≤ ℓ`):
`P(lcsLen(X, Y) ≥ ℓ) ≤ (2n + 1) * (V_0 / V_min) * (λ^ℓ / (4z)^(2n))`. -/
lemma tail_prob_le {tree : CertTree} (hcert : CertSpec tree) (n ℓ : Nat) (hℓ1 : 1 ≤ ℓ) :
    ((Finset.univ.filter (fun xy : (Fin n → Fin 4) × (Fin n → Fin 4) =>
        ℓ ≤ lcsLen (List.ofFn xy.1) (List.ofFn xy.2))).card : ℝ) / (4 : ℝ) ^ (2 * n) ≤
      (2 * (n : ℝ) + 1) * (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) *
        (lamR ^ ℓ / (4 * zR) ^ (2 * n)) := by
  set Bad := Finset.univ.filter (fun xy : (Fin n → Fin 4) × (Fin n → Fin 4) =>
      ℓ ≤ lcsLen (List.ofFn xy.1) (List.ofFn xy.2))
  let GoodW (k : Nat) : Finset (Fin k → Move) :=
    Finset.univ.filter (fun w : Fin k → Move =>
      (runHint tree 0 (List.ofFn w)).isSome ∧
      countDiags (List.ofFn w) = ℓ ∧
      totalCharCost (List.ofFn w) ≤ 2 * n)
  -- Every bad pair is covered by some k ≤ 2n and w ∈ GoodW k
  have hsub : Bad ⊆ (Finset.range (2 * n + 1)).biUnion (fun k =>
      (GoodW k).biUnion (fun w => matchPairs n (replayCanon tree 0 0 (List.ofFn w)))) := by
    intro xy hxy
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨canonMs, jEnd, _, hcd, hcc, hlen, hrh, px, py, hrep, hpx, hpy, _, htx, hty⟩ :=
      exists_canon_walk_for_pair hcert hℓ1 hxy
    simp only [List.length_ofFn] at hcc hlen hpx hpy
    refine Finset.mem_biUnion.mpr ⟨canonMs.length, Finset.mem_range.mpr (by omega), ?_⟩
    let w : Fin canonMs.length → Move := fun i => canonMs[i.val]'i.isLt
    have hof : List.ofFn w = canonMs := List.ofFn_getElem
    refine Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩
    · simp only [GoodW, Finset.mem_filter, Finset.mem_univ, true_and, hof, hrh, Option.isSome_some]
      exact ⟨hcd, by omega⟩
    · simp only [hof, hrep, matchPairs, hpx, hpy, and_self, ↓reduceIte, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨htx, hty⟩
  -- Union bound over k and w
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ k ∈ Finset.range (2 * n + 1),
        ∑ w ∈ GoodW k, ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ) := by
    have h1 : Bad.card ≤ ∑ k ∈ Finset.range (2 * n + 1),
        ∑ w ∈ GoodW k, (matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card := by
      calc Bad.card
          ≤ ((Finset.range (2 * n + 1)).biUnion (fun k =>
              (GoodW k).biUnion (fun w => matchPairs n (replayCanon tree 0 0 (List.ofFn w))))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k ∈ Finset.range (2 * n + 1),
              ((GoodW k).biUnion (fun w => matchPairs n (replayCanon tree 0 0 (List.ofFn w)))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.range (2 * n + 1),
              ∑ w ∈ GoodW k, (matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    exact_mod_cast h1
  -- For each k, bound the inner sum using cw_k_steps
  have hinner : ∀ k ∈ Finset.range (2 * n + 1),
      (∑ w ∈ GoodW k, ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ)) / (4 : ℝ) ^ (2 * n) ≤
        (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * (lamR ^ ℓ / (4 * zR) ^ (2 * n)) := by
    intro k _
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (2 * n) := by positivity
    have h4zpos : (0 : ℝ) < (4 * zR) ^ (2 * n) := pow_pos four_zR_pos _
    have hlampos : (0 : ℝ) < lamR ^ ℓ := pow_pos lamR_pos _
    have hvminpos : (0 : ℝ) < (certVMin : ℝ) := by unfold certVMin; norm_num
    -- Per-word inequality: card / 4^(2n) ≤ (lamR^ℓ / (4*zR)^(2n)) * (pathWeight * V(jEnd) / V_min)
    have hword : ∀ w ∈ GoodW k,
        ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ) / (4 : ℝ) ^ (2 * n) ≤
        (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
          (match runHint tree 0 (List.ofFn w) with
           | none => (0 : ℝ)
           | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) := by
      intro w hw
      simp only [GoodW, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨his, hcd, hcc⟩
      cases hrh : runHint tree 0 (List.ofFn w) with
      | none => simp [hrh] at his
      | some jEnd =>
        have hjEnd : jEnd < numStates := runHint_lt_numStates hcert (by decide : 0 < numStates) hrh
        have hvj : (certVMin : ℝ) ≤ ((tree.getCodeVal certDepth jEnd).2 : ℝ) :=
          Nat.cast_le.mpr (hcert.vmin jEnd hjEnd)
        -- Bound card of matchPairs by 4^(2n - totalCharCost)
        have hmp : ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ) ≤
            (4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) := by
          cases hrep : replayCanon tree 0 0 (List.ofFn w) with
          | none => simp [matchPairs]
          | some xy =>
            rcases xy with ⟨px, py⟩
            by_cases hlen : px.length ≤ n ∧ py.length ≤ n
            · have hle := card_matchPairs_le n px py hlen.1 hlen.2
              have hcl := replayCanon_len hrep
              rw [hcl] at hle
              exact_mod_cast hle
            · simp [matchPairs, hlen]
        -- (4 * zR)^(2n) ≤ (4 * zR)^(totalCharCost) since 4 * zR ≤ 1 and totalCharCost ≤ 2n
        have hpow : (4 * zR) ^ (2 * n) ≤ (4 * zR) ^ (totalCharCost (List.ofFn w)) :=
          pow_le_pow_of_le_one (le_of_lt four_zR_pos) four_zR_le_one hcc
        have h4pow : (4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) *
            (4 : ℝ) ^ (totalCharCost (List.ofFn w)) = (4 : ℝ) ^ (2 * n) := by
          rw [← pow_add, Nat.sub_add_cancel hcc]
        have hstep1 : (4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) / (4 : ℝ) ^ (2 * n) ≤
            zR ^ (totalCharCost (List.ofFn w)) / (4 * zR) ^ (2 * n) := by
          rw [div_le_div_iff₀ h4pos h4zpos]
          calc (4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) * (4 * zR) ^ (2 * n)
              ≤ (4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) * (4 * zR) ^ (totalCharCost (List.ofFn w)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = ((4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) * (4 : ℝ) ^ (totalCharCost (List.ofFn w))) *
                  zR ^ (totalCharCost (List.ofFn w)) := by rw [mul_pow]; ring
            _ = (4 : ℝ) ^ (2 * n) * zR ^ (totalCharCost (List.ofFn w)) := by rw [h4pow]
            _ = zR ^ (totalCharCost (List.ofFn w)) * (4 : ℝ) ^ (2 * n) := by ring
        have hpw_eq : lamR ^ ℓ * pathWeight (List.ofFn w) = zR ^ (totalCharCost (List.ofFn w)) := by
          unfold pathWeight
          rw [hcd]
          field_simp [ne_of_gt hlampos]
        have hstep2 : zR ^ (totalCharCost (List.ofFn w)) / (4 * zR) ^ (2 * n) ≤
            (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
              (pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) := by
          have h1 : (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
              (pathWeight (List.ofFn w) * (certVMin : ℝ)) =
              zR ^ (totalCharCost (List.ofFn w)) / (4 * zR) ^ (2 * n) := by
            rw [← hpw_eq]
            field_simp [ne_of_gt h4zpos, ne_of_gt hvminpos]
          rw [← h1]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hvj (pathWeight_nonneg _)
        calc ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ) / (4 : ℝ) ^ (2 * n)
            ≤ (4 : ℝ) ^ (2 * n - totalCharCost (List.ofFn w)) / (4 : ℝ) ^ (2 * n) :=
              div_le_div_of_nonneg_right hmp (le_of_lt h4pos)
          _ ≤ zR ^ (totalCharCost (List.ofFn w)) / (4 * zR) ^ (2 * n) := hstep1
          _ ≤ _ := hstep2
    have hsum_nonneg : ∀ w : Fin k → Move,
        0 ≤ (match runHint tree 0 (List.ofFn w) with
             | none => (0 : ℝ)
             | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) := by
      intro w
      cases runHint tree 0 (List.ofFn w) with
      | none => exact le_refl 0
      | some jEnd => exact mul_nonneg (pathWeight_nonneg _) (Nat.cast_nonneg _)
    calc (∑ w ∈ GoodW k, ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ)) / (4 : ℝ) ^ (2 * n)
        = ∑ w ∈ GoodW k, ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ) / (4 : ℝ) ^ (2 * n) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      _ ≤ ∑ w ∈ GoodW k,
            (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
              (match runHint tree 0 (List.ofFn w) with
               | none => (0 : ℝ)
               | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) :=
          Finset.sum_le_sum hword
      _ = (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
            ∑ w ∈ GoodW k,
              (match runHint tree 0 (List.ofFn w) with
               | none => (0 : ℝ)
               | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
            ∑ w : Fin k → Move,
              (match runHint tree 0 (List.ofFn w) with
               | none => (0 : ℝ)
               | some jEnd => pathWeight (List.ofFn w) * ((tree.getCodeVal certDepth jEnd).2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_univ_sum_of_nonneg hsum_nonneg
      _ ≤ (lamR ^ ℓ / ((4 * zR) ^ (2 * n) * (certVMin : ℝ))) *
            ((tree.getCodeVal certDepth 0).2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left (cw_k_steps hcert k 0 (by decide : 0 < numStates)) (by positivity)
      _ = (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * (lamR ^ ℓ / (4 * zR) ^ (2 * n)) := by
          ring
  calc (Bad.card : ℝ) / (4 : ℝ) ^ (2 * n)
      ≤ (∑ k ∈ Finset.range (2 * n + 1),
          ∑ w ∈ GoodW k, ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ)) / (4 : ℝ) ^ (2 * n) :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ k ∈ Finset.range (2 * n + 1),
          (∑ w ∈ GoodW k, ((matchPairs n (replayCanon tree 0 0 (List.ofFn w))).card : ℝ)) / (4 : ℝ) ^ (2 * n) := by
        rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1),
          (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * (lamR ^ ℓ / (4 * zR) ^ (2 * n)) :=
        Finset.sum_le_sum hinner
    _ = (2 * (n : ℝ) + 1) * (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) *
          (lamR ^ ℓ / (4 * zR) ^ (2 * n)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### Section 5: Pure-Rational Endgame (`chvatalSankoff4 ≤ 83 / 120`) -/

/-- Exact integer verification of `λ^83 < (4z)^240`, i.e., `1756329^83 * 1000^240 < 10^7^83 * 548^240`. -/
lemma key_rational_ineq :
    (1756329 : ℕ) ^ 83 * 1000 ^ 240 < 10000000 ^ 83 * (4 * 137) ^ 240 := by
  decide

noncomputable def rhoR : ℝ := lamR ^ 83 / (4 * zR) ^ 240

lemma rhoR_pos : 0 < rhoR := by
  unfold rhoR
  exact div_pos (pow_pos lamR_pos 83) (pow_pos four_zR_pos 240)

lemma rhoR_lt_one : rhoR < 1 := by
  unfold rhoR lamR zR
  rw [div_lt_one (by positivity)]
  have hk : ((1756329 : ℕ) ^ 83 * 1000 ^ 240 : ℝ) < ((10000000 : ℕ) ^ 83 * (4 * 137) ^ 240 : ℝ) := by
    exact_mod_cast key_rational_ineq
  have h1 : ((1756329 : ℝ) / 10000000) ^ 83 = (1756329 : ℝ) ^ 83 / (10000000 : ℝ) ^ 83 := by
    rw [div_pow]
  have h2 : (4 * ((137 : ℝ) / 1000)) ^ 240 = ((4 * 137 : ℝ) ^ 240) / (1000 : ℝ) ^ 240 := by
    have : 4 * ((137 : ℝ) / 1000) = (4 * 137 : ℝ) / 1000 := by ring
    rw [this, div_pow]
  rw [h1, h2, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast at hk
  linarith

/-- Elementary quadratic lower bound `(1 + δ)^q ≥ (q * (q - 1) / 2) * δ^2` for `δ ≥ 0` and `q ≥ 2`. -/
lemma one_add_pow_ge_quad {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ q : ℕ, 1 + (q : ℝ) * δ + ((q * (q - 1) : ℕ) : ℝ) / 2 * δ ^ 2 ≤ (1 + δ) ^ q := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hq_id : (((q + 1) * q : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) + 2 * (q : ℝ) := by
      cases q with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have hpow : (1 + δ) ^ (q + 1) = (1 + δ) ^ q * (1 + δ) := pow_succ (1 + δ) q
    rw [hpow]
    have hmul : (1 + (q : ℝ) * δ + ((q * (q - 1) : ℕ) : ℝ) / 2 * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ q * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnonneg : 0 ≤ ((q * (q - 1) : ℕ) : ℝ) / 2 * δ ^ 3 := by positivity
    simp only [Nat.add_sub_cancel]
    rw [hq_id]
    push_cast at hmul hnonneg ⊢
    nlinarith

/-- Elementary limit `(2 * n + 1) * ρ^(n / 120) → 0` for `0 < ρ < 1`. -/
lemma tendsto_linear_mul_rho_div {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * ρ ^ (n / 120)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := 1 / ρ - 1
  have hδ : 0 < δ := by
    unfold δ
    rw [sub_pos, lt_div_iff₀ hρ0, one_mul]
    exact hρ1
  have hinv : 1 + δ = 1 / ρ := by unfold δ; ring
  -- Choose Q large enough that 1000 / (Q * δ^2) < ε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1000 / (ε * δ ^ 2))
  refine ⟨120 * (Q + 2), fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set q := n / 120
  have hq_ge : Q + 2 ≤ q := by omega
  have hq1_pos : (0 : ℝ) < (q - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_le : (2 * (n : ℝ) + 1) ≤ 400 * (q : ℝ) := by
    have h1 : n < 120 * (q + 1) := by omega
    have h2 : (n : ℝ) ≤ 120 * ((q : ℝ) + 1) := by exact_mod_cast (Nat.le_of_lt h1)
    have h3 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hquad := one_add_pow_ge_quad (le_of_lt hδ) q
  rw [hinv, one_div_pow, one_div] at hquad
  have hq_cast : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [hq_cast] at hquad
  have hquad' : (q : ℝ) * ((q : ℝ) - 1) / 2 * δ ^ 2 ≤ (ρ ^ q)⁻¹ := by
    have h1 : 0 ≤ 1 + (q : ℝ) * δ := by positivity
    linarith
  have hρq_pos : 0 < ρ ^ q := pow_pos hρ0 q
  have hρq_le : ρ ^ q ≤ 2 / ((q : ℝ) * ((q : ℝ) - 1) * δ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hquad' (le_of_lt hρq_pos)
    rw [mul_inv_cancel₀ (ne_of_gt hρq_pos)] at hmul
    linarith
  have hQ_le : (Q : ℝ) < (q : ℝ) - 1 := by
    have : Q + 1 < q := by omega
    have : ((Q + 1 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hstep : (2 * (n : ℝ) + 1) * ρ ^ q ≤ 800 / (((q : ℝ) - 1) * δ ^ 2) := by
    calc (2 * (n : ℝ) + 1) * ρ ^ q
        ≤ (400 * (q : ℝ)) * (2 / ((q : ℝ) * ((q : ℝ) - 1) * δ ^ 2)) :=
          mul_le_mul hn_le hρq_le (le_of_lt hρq_pos) (by positivity)
      _ = 800 / (((q : ℝ) - 1) * δ ^ 2) := by
          field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos, ne_of_gt hδ]
          ring
  have hfinal : 800 / (((q : ℝ) - 1) * δ ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1000 < (Q : ℝ) * (ε * δ ^ 2) := by
      rwa [div_lt_iff₀ (by positivity)] at hQ
    have h2 : (Q : ℝ) * (ε * δ ^ 2) < ((q : ℝ) - 1) * (ε * δ ^ 2) :=
      mul_lt_mul_of_pos_right hQ_le (by positivity)
    linarith
  linarith

/-- Per-`n` expectation upper bound:
`expectedLCS4 n / n ≤ 83 / 120 + C * (2n + 1) * rhoR^(n / 120)`. -/
lemma expectedLCS4_div_le_83_120_add {tree : CertTree} (hcert : CertSpec tree)
    {n : Nat} (hn : 1 ≤ n) :
    expectedLCS4 n / (n : ℝ) ≤
      (83 : ℝ) / 120 +
        ((((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * ((4 * zR) ^ 240)⁻¹) *
          ((2 * (n : ℝ) + 1) * rhoR ^ (n / 120)) := by
  set ℓ : Nat := 83 * n / 120 + 1
  have hℓ1 : 1 ≤ ℓ := by omega
  set Bad := Finset.univ.filter (fun xy : (Fin n → Fin 4) × (Fin n → Fin 4) =>
      ℓ ≤ lcsLen (List.ofFn xy.1) (List.ofFn xy.2))
  set Good := Finset.univ.filter (fun xy : (Fin n → Fin 4) × (Fin n → Fin 4) =>
      ¬ ℓ ≤ lcsLen (List.ofFn xy.1) (List.ofFn xy.2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (2 * n) := by positivity
  -- Split double sum into Good + Bad
  have hsum_eq :
      ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ) =
      ∑ xy ∈ Good, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) +
      ∑ xy ∈ Bad, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) := by
    rw [← Fintype.sum_prod_type']
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ((Fin n → Fin 4) × (Fin n → Fin 4)))
      (fun xy => ℓ ≤ lcsLen (List.ofFn xy.1) (List.ofFn xy.2))
      (fun xy => (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ))
    linarith
  -- Bound Good terms by (83 / 120) * n
  have hgood : ∑ xy ∈ Good, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) ≤
      (4 : ℝ) ^ (2 * n) * ((83 : ℝ) / 120 * (n : ℝ)) := by
    have hpt : ∀ xy ∈ Good, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) ≤ (83 : ℝ) / 120 * (n : ℝ) := by
      intro xy hxy
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxy
      have hnat : 120 * lcsLen (List.ofFn xy.1) (List.ofFn xy.2) ≤ 83 * n := by omega
      have hr : (120 : ℝ) * (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) ≤ 83 * (n : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hcard_good : (Good.card : ℝ) ≤ (4 : ℝ) ^ (2 * n) := by
      have h1 : Good.card ≤ (Finset.univ : Finset ((Fin n → Fin 4) × (Fin n → Fin 4))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.univ : Finset ((Fin n → Fin 4) × (Fin n → Fin 4))).card = 4 ^ (2 * n) := by
        simp [Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]
      rw [h2] at h1
      exact_mod_cast h1
    calc ∑ xy ∈ Good, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ)
        ≤ ∑ _xy ∈ Good, ((83 : ℝ) / 120 * (n : ℝ)) := Finset.sum_le_sum hpt
      _ = (Good.card : ℝ) * ((83 : ℝ) / 120 * (n : ℝ)) := by simp
      _ ≤ (4 : ℝ) ^ (2 * n) * ((83 : ℝ) / 120 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_good (by positivity)
  -- Bound Bad terms by n
  have hbad : ∑ xy ∈ Bad, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) ≤ (Bad.card : ℝ) * (n : ℝ) := by
    have hpt : ∀ xy ∈ Bad, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) ≤ (n : ℝ) := by
      intro xy _
      have h1 : lcsLen (List.ofFn xy.1) (List.ofFn xy.2) ≤ (List.ofFn xy.1).length :=
        lcsLen_le_left _ _
      simp only [List.length_ofFn] at h1
      exact_mod_cast h1
    calc ∑ xy ∈ Bad, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ)
        ≤ ∑ _xy ∈ Bad, (n : ℝ) := Finset.sum_le_sum hpt
      _ = (Bad.card : ℝ) * (n : ℝ) := by simp
  -- Combine into expectedLCS4 n / n ≤ 83/120 + P(Bad)
  have hexp : expectedLCS4 n / (n : ℝ) ≤ (83 : ℝ) / 120 + (Bad.card : ℝ) / (4 : ℝ) ^ (2 * n) := by
    unfold expectedLCS4
    rw [hsum_eq]
    have htot : ∑ xy ∈ Good, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) +
        ∑ xy ∈ Bad, (lcsLen (List.ofFn xy.1) (List.ofFn xy.2) : ℝ) ≤
        (4 : ℝ) ^ (2 * n) * ((83 : ℝ) / 120 * (n : ℝ)) + (Bad.card : ℝ) * (n : ℝ) :=
      add_le_add hgood hbad
    have hdiv1 := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (le_of_lt h4pos))
    have hdiv2 := div_le_div_of_nonneg_right hdiv1 (le_of_lt hn_pos)
    have hsimp : ((4 : ℝ) ^ (2 * n))⁻¹ *
        ((4 : ℝ) ^ (2 * n) * ((83 : ℝ) / 120 * (n : ℝ)) + (Bad.card : ℝ) * (n : ℝ)) / (n : ℝ) =
        (83 : ℝ) / 120 + (Bad.card : ℝ) / (4 : ℝ) ^ (2 * n) := by
      field_simp [ne_of_gt h4pos, ne_of_gt hn_pos]
    linarith
  -- Bound lamR^ℓ / (4*zR)^(2n) ≤ ((4*zR)^240)⁻¹ * rhoR^(n / 120)
  have hratio : lamR ^ ℓ / (4 * zR) ^ (2 * n) ≤ ((4 * zR) ^ 240)⁻¹ * rhoR ^ (n / 120) := by
    set q := n / 120
    have h83q : 83 * q ≤ ℓ := by omega
    have h2n_le : 2 * n ≤ 240 * q + 240 := by omega
    have hnum : lamR ^ ℓ ≤ (lamR ^ 83) ^ q := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (le_of_lt lamR_pos) lamR_le_one h83q
    have hden : ((4 * zR) ^ 240) ^ q * (4 * zR) ^ 240 ≤ (4 * zR) ^ (2 * n) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (le_of_lt four_zR_pos) four_zR_le_one h2n_le
    have hden_pos : 0 < ((4 * zR) ^ 240) ^ q * (4 * zR) ^ 240 := by
      exact mul_pos (pow_pos (pow_pos four_zR_pos 240) q) (pow_pos four_zR_pos 240)
    have h1 : lamR ^ ℓ / (4 * zR) ^ (2 * n) ≤
        (lamR ^ 83) ^ q / (((4 * zR) ^ 240) ^ q * (4 * zR) ^ 240) :=
      div_le_div₀ (pow_nonneg (pow_nonneg (le_of_lt lamR_pos) 83) q) hnum hden_pos hden
    have h2 : (lamR ^ 83) ^ q / (((4 * zR) ^ 240) ^ q * (4 * zR) ^ 240) =
        ((4 * zR) ^ 240)⁻¹ * rhoR ^ q := by
      unfold rhoR
      rw [div_pow]
      field_simp [ne_of_gt (pow_pos four_zR_pos 240)]
    linarith
  have htail := tail_prob_le hcert n ℓ hℓ1
  have hcoeff : 0 ≤ (2 * (n : ℝ) + 1) * (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) := by
    unfold certVMin; positivity
  have htail2 : (Bad.card : ℝ) / (4 : ℝ) ^ (2 * n) ≤
      ((((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * ((4 * zR) ^ 240)⁻¹) *
        ((2 * (n : ℝ) + 1) * rhoR ^ (n / 120)) := by
    calc (Bad.card : ℝ) / (4 : ℝ) ^ (2 * n)
        ≤ (2 * (n : ℝ) + 1) * (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) *
            (lamR ^ ℓ / (4 * zR) ^ (2 * n)) := htail
      _ ≤ (2 * (n : ℝ) + 1) * (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) *
            (((4 * zR) ^ 240)⁻¹ * rhoR ^ (n / 120)) := mul_le_mul_of_nonneg_left hratio hcoeff
      _ = ((((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * ((4 * zR) ^ 240)⁻¹) *
            ((2 * (n : ℝ) + 1) * rhoR ^ (n / 120)) := by ring
  linarith

/-- Main analytic theorem: any valid `CertSpec tree` implies `chvatalSankoff4 ≤ 83 / 120`. -/
theorem chvatalSankoff4_le_83_120_of_certSpec {tree : CertTree} (hcert : CertSpec tree) :
    chvatalSankoff4 ≤ (83 : ℝ) / 120 := by
  set C : ℝ := (((tree.getCodeVal certDepth 0).2 : ℝ) / (certVMin : ℝ)) * ((4 * zR) ^ 240)⁻¹
  have hlim_rhs : Tendsto (fun n : ℕ => (83 : ℝ) / 120 + C * ((2 * (n : ℝ) + 1) * rhoR ^ (n / 120)))
      atTop (𝓝 ((83 : ℝ) / 120)) := by
    have h0 := tendsto_linear_mul_rho_div rhoR_pos rhoR_lt_one
    have h1 := h0.const_mul C
    rw [mul_zero] at h1
    simpa using h1.const_add ((83 : ℝ) / 120)
  have hev : ∀ᶠ n : ℕ in atTop,
      expectedLCS4 n / (n : ℝ) ≤ (83 : ℝ) / 120 + C * ((2 * (n : ℝ) + 1) * rhoR ^ (n / 120)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact expectedLCS4_div_le_83_120_add hcert hn
  exact le_of_tendsto_of_tendsto tendsto_chvatalSankoff4_aux hlim_rhs hev

/-- Finite-`n` corollary: `expectedLCS4 n ≤ (83 / 120) * n` for all `n ≥ 1`. -/
theorem expectedLCS4_le_83_120_of_certSpec {tree : CertTree} (hcert : CertSpec tree)
    (n : ℕ) (hn : 1 ≤ n) :
    expectedLCS4 n ≤ ((83 : ℝ) / 120) * (n : ℝ) :=
  expectedLCS4_le_of_chvatalSankoff4_le (chvatalSankoff4_le_83_120_of_certSpec hcert) n hn

end ChvatalSankoff31b

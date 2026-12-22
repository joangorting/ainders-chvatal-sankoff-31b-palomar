module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ChvatalSankoff31b

/-- Moves of the single-step automaton `S**^{red}(4,3)`: 4 DOWN, 4 RIGHT, 4 DIAG moves. -/
inductive Move where
  | down (d : Fin 4)
  | right (d : Fin 4)
  | diag (d : Fin 4)
  deriving DecidableEq, Repr

/-- Enumerate all 12 moves explicitly. -/
def allMoves : List Move :=
  [ .down 0, .down 1, .down 2, .down 3,
    .right 0, .right 1, .right 2, .right 3,
    .diag 0, .diag 1, .diag 2, .diag 3 ]

def Move.isDiag : Move → Bool
  | .diag _ => true
  | _ => false

def Move.charCost : Move → Nat
  | .down _ => 1
  | .right _ => 1
  | .diag _ => 2

/-- Balanced binary tree storing packed `(stateCode, V_i)` pairs indexed by LSB bits of `idx`. -/
inductive KVTree where
  | leaf (code val : Nat)
  | node (l r : KVTree)

def KVTree.get : Nat → KVTree → Nat → Nat × Nat
  | 0, .leaf c v, _ => (c, v)
  | _ + 1, .leaf c v, _ => (c, v)
  | 0, .node l _, _ => KVTree.get 0 l 0
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then KVTree.get d l (idx / 2)
    else KVTree.get d r (idx / 2)

/-- Explicit 24 permutations of `{0,1,2,3}` (fixing dead letter `4`). -/
@[inline] def permFun (p c : Nat) : Nat :=
  match p with
  | 0 => match c with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4
  | 1 => match c with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  | 2 => match c with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | _ => 4
  | 3 => match c with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4
  | 4 => match c with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4
  | 5 => match c with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 4
  | 6 => match c with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | _ => 4
  | 7 => match c with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
  | 8 => match c with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | _ => 4
  | 9 => match c with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 4
  | 10 => match c with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | _ => 4
  | 11 => match c with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0 | _ => 4
  | 12 => match c with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | _ => 4
  | 13 => match c with | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1 | _ => 4
  | 14 => match c with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | _ => 4
  | 15 => match c with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 | _ => 4
  | 16 => match c with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | _ => 4
  | 17 => match c with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 | _ => 4
  | 18 => match c with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 4
  | 19 => match c with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1 | _ => 4
  | 20 => match c with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 | _ => 4
  | 21 => match c with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 | _ => 4
  | 22 => match c with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | _ => 4
  | 23 => match c with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 4
  | _ => c

/-- Inverse of `permFun p` on `{0,1,2,3}` (fixing dead letter `4`). -/
@[inline] def permInv (p c : Nat) : Nat :=
  match p with
  | 0 => match c with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4
  | 1 => match c with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  | 2 => match c with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | _ => 4
  | 3 => match c with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4
  | 4 => match c with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4
  | 5 => match c with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 4
  | 6 => match c with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | _ => 4
  | 7 => match c with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
  | 8 => match c with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | _ => 4
  | 9 => match c with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 4
  | 10 => match c with | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1 | _ => 4
  | 11 => match c with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1 | _ => 4
  | 12 => match c with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | _ => 4
  | 13 => match c with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 | _ => 4
  | 14 => match c with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | _ => 4
  | 15 => match c with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 | _ => 4
  | 16 => match c with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | _ => 4
  | 17 => match c with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | _ => 4
  | 18 => match c with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 4
  | 19 => match c with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0 | _ => 4
  | 20 => match c with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 | _ => 4
  | 21 => match c with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 | _ => 4
  | 22 => match c with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 | _ => 4
  | 23 => match c with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 4
  | _ => c

def permFin (p : Nat) (d : Fin 4) : Fin 4 :=
  if h : p < 24 then
    ⟨permFun p d.val, by
      have hp : ∀ p : Fin 24, ∀ c : Fin 4, permFun p.val c.val < 4 := by decide
      exact hp ⟨p, h⟩ d⟩
  else d

def permFinInv (p : Nat) (d : Fin 4) : Fin 4 :=
  if h : p < 24 then
    ⟨permInv p d.val, by
      have hp : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val c.val < 4 := by decide
      exact hp ⟨p, h⟩ d⟩
  else d

lemma permFun_lt_four {p c : Nat} (hp : p < 24) (hc : c < 4) : permFun p c < 4 := by
  have h : ∀ p : Fin 24, ∀ c : Fin 4, permFun p.val c.val < 4 := by decide
  exact h ⟨p, hp⟩ ⟨c, hc⟩

lemma permFun_le_four {p c : Nat} (hp : p < 24) (hc : c ≤ 4) : permFun p c ≤ 4 := by
  have h : ∀ p : Fin 24, ∀ c : Fin 5, permFun p.val c.val ≤ 4 := by decide
  exact h ⟨p, hp⟩ ⟨c, Nat.lt_succ_of_le hc⟩

lemma permFun_four {p : Nat} (hp : p < 24) : permFun p 4 = 4 := by
  have h : ∀ p : Fin 24, permFun p.val 4 = 4 := by decide
  exact h ⟨p, hp⟩

lemma permInv_permFun {p c : Nat} (hp : p < 24) (hc : c < 4) : permInv p (permFun p c) = c := by
  have h : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val (permFun p.val c.val) = c.val := by decide
  exact h ⟨p, hp⟩ ⟨c, hc⟩

lemma permFun_permInv {p c : Nat} (hp : p < 24) (hc : c < 4) : permFun p (permInv p c) = c := by
  have h : ∀ p : Fin 24, ∀ c : Fin 4, permFun p.val (permInv p.val c.val) = c.val := by decide
  exact h ⟨p, hp⟩ ⟨c, hc⟩

lemma permFun_beq_iff {p y d : Nat} (hp : p < 24) (hy : y ≤ 4) (hd : d < 4) :
    (permFun p y == permFun p d) = (y == d) := by
  have h : ∀ p : Fin 24, ∀ y : Fin 5, ∀ d : Fin 4,
      (permFun p.val y.val == permFun p.val d.val) = (y.val == d.val) := by decide
  exact h ⟨p, hp⟩ ⟨y, Nat.lt_succ_of_le hy⟩ ⟨d, hd⟩

lemma permFinInv_permFin {p : Nat} (hp : p < 24) (d : Fin 4) :
    permFinInv p (permFin p d) = d := by
  ext
  simp [permFin, permFinInv, hp, permInv_permFun hp d.isLt]

lemma permFin_permFinInv {p : Nat} (hp : p < 24) (d : Fin 4) :
    permFin p (permFinInv p d) = d := by
  ext
  simp [permFin, permFinInv, hp, permFun_permInv hp d.isLt]

def applyPermMove (p : Nat) : Move → Move
  | .down d => .down (permFin p d)
  | .right d => .right (permFin p d)
  | .diag d => .diag (permFin p d)

@[inline] def getBit4 (m d : Nat) : Bool :=
  match d with
  | 0 => m % 2 == 1
  | 1 => (m / 2) % 2 == 1
  | 2 => (m / 4) % 2 == 1
  | 3 => (m / 8) % 2 == 1
  | _ => false

@[inline] def mkMask4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

@[inline] def mkMask3 (b0 b1 b2 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)

@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

@[inline] def packCode (x0 x1 x2 x3 y0 y1 y2 dxm dym vm um : Nat) : Nat :=
  ((((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) * 8 + x1) * 8 + x0)

@[inline] def permMask4 (p m : Nat) : Nat :=
  mkMask4 (getBit4 m (permInv p 0)) (getBit4 m (permInv p 1))
          (getBit4 m (permInv p 2)) (getBit4 m (permInv p 3))

def applyPermCode (p code : Nat) : Nat :=
  let x0 := code % 8; let c1 := code / 8
  let x1 := c1 % 8; let c2 := c1 / 8
  let x2 := c2 % 8; let c3 := c2 / 8
  let x3 := c3 % 8; let c4 := c3 / 8
  let y0 := c4 % 8; let c5 := c4 / 8
  let y1 := c5 % 8; let c6 := c5 / 8
  let y2 := c6 % 8; let c7 := c6 / 8
  let dxm := c7 % 16; let c8 := c7 / 16
  let dym := c8 % 8; let c9 := c8 / 8
  let vm := c9 % 16; let um := c9 / 16
  packCode (permFun p x0) (permFun p x1) (permFun p x2) (permFun p x3)
           (permFun p y0) (permFun p y1) (permFun p y2)
           dxm dym (permMask4 p vm) (permMask4 p um)

/-- Unpacked state of `S**^{red}(4,3)`. -/
structure RawSt where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  y0 : Nat
  y1 : Nat
  y2 : Nat
  dxm : Nat
  dym : Nat
  vm : Nat
  um : Nat
  deriving DecidableEq, Repr

def RawSt.valid (s : RawSt) : Prop :=
  s.x0 ≤ 4 ∧ s.x1 ≤ 4 ∧ s.x2 ≤ 4 ∧ s.x3 ≤ 4 ∧
  s.y0 ≤ 4 ∧ s.y1 ≤ 4 ∧ s.y2 ≤ 4 ∧
  s.dxm < 16 ∧ s.dym < 8 ∧ s.vm < 16 ∧ s.um < 16

def packSt (s : RawSt) : Nat :=
  packCode s.x0 s.x1 s.x2 s.x3 s.y0 s.y1 s.y2 s.dxm s.dym s.vm s.um

def unpackSt (code : Nat) : RawSt :=
  let x0 := code % 8; let c1 := code / 8
  let x1 := c1 % 8; let c2 := c1 / 8
  let x2 := c2 % 8; let c3 := c2 / 8
  let x3 := c3 % 8; let c4 := c3 / 8
  let y0 := c4 % 8; let c5 := c4 / 8
  let y1 := c5 % 8; let c6 := c5 / 8
  let y2 := c6 % 8; let c7 := c6 / 8
  let dxm := c7 % 16; let c8 := c7 / 16
  let dym := c8 % 8; let c9 := c8 / 8
  let vm := c9 % 16; let um := c9 / 16
  ⟨x0, x1, x2, x3, y0, y1, y2, dxm, dym, vm, um⟩

def applyPermSt (p : Nat) (s : RawSt) : RawSt :=
  ⟨permFun p s.x0, permFun p s.x1, permFun p s.x2, permFun p s.x3,
   permFun p s.y0, permFun p s.y1, permFun p s.y2,
   s.dxm, s.dym, permMask4 p s.vm, permMask4 p s.um⟩

lemma mkMask4_lt_16 (b0 b1 b2 b3 : Bool) : mkMask4 b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

lemma mkMask3_lt_8 (b0 b1 b2 : Bool) : mkMask3 b0 b1 b2 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

lemma permMask4_lt_16 (p m : Nat) : permMask4 p m < 16 :=
  mkMask4_lt_16 _ _ _ _

lemma unpackSt_packSt {s : RawSt} (hs : s.valid) : unpackSt (packSt s) = s := by
  rcases s with ⟨x0, x1, x2, x3, y0, y1, y2, dxm, dym, vm, um⟩
  simp only [RawSt.valid] at hs
  rcases hs with ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, hdx, hdy, hv, hu⟩
  unfold unpackSt packSt packCode
  simp only []
  congr 1 <;> omega

lemma applyPermCode_packSt {p : Nat} {s : RawSt} (hs : s.valid) :
    applyPermCode p (packSt s) = packSt (applyPermSt p s) := by
  rcases s with ⟨x0, x1, x2, x3, y0, y1, y2, dxm, dym, vm, um⟩
  simp only [RawSt.valid] at hs
  rcases hs with ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, hdx, hdy, hv, hu⟩
  unfold applyPermCode packSt applyPermSt packCode
  simp only []
  have h0 : ((((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) * 8 + x1) * 8 + x0) % 8 = x0 := by omega
  have h1 : ((((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) * 8 + x1) * 8 + x0) / 8 =
            (((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) * 8 + x1) := by omega
  have h2 : (((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) * 8 + x1) % 8 = x1 := by omega
  have h3 : (((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) * 8 + x1) / 8 =
            ((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) := by omega
  have h4 : ((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) % 8 = x2 := by omega
  have h5 : ((((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) * 8 + x2) / 8 =
            (((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) := by omega
  have h6 : (((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) % 8 = x3 := by omega
  have h7 : (((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) * 8 + x3) / 8 =
            ((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) := by omega
  have h8 : ((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) % 8 = y0 := by omega
  have h9 : ((((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) * 8 + y0) / 8 =
            (((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) := by omega
  have h10 : (((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) % 8 = y1 := by omega
  have h11 : (((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) * 8 + y1) / 8 =
            ((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) := by omega
  have h12 : ((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) % 8 = y2 := by omega
  have h13 : ((((um * 16 + vm) * 8 + dym) * 16 + dxm) * 8 + y2) / 8 =
            (((um * 16 + vm) * 8 + dym) * 16 + dxm) := by omega
  have h14 : (((um * 16 + vm) * 8 + dym) * 16 + dxm) % 16 = dxm := by omega
  have h15 : (((um * 16 + vm) * 8 + dym) * 16 + dxm) / 16 = ((um * 16 + vm) * 8 + dym) := by omega
  have h16 : ((um * 16 + vm) * 8 + dym) % 8 = dym := by omega
  have h17 : ((um * 16 + vm) * 8 + dym) / 8 = (um * 16 + vm) := by omega
  have h18 : (um * 16 + vm) % 16 = vm := by omega
  have h19 : (um * 16 + vm) / 16 = um := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

lemma applyPermSt_valid {p : Nat} {s : RawSt} (hp : p < 24) (hs : s.valid) :
    (applyPermSt p s).valid := by
  rcases hs with ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, hdx, hdy, hv, hu⟩
  exact ⟨permFun_le_four hp hx0, permFun_le_four hp hx1, permFun_le_four hp hx2,
    permFun_le_four hp hx3, permFun_le_four hp hy0, permFun_le_four hp hy1,
    permFun_le_four hp hy2, hdx, hdy, permMask4_lt_16 p s.vm, permMask4_lt_16 p s.um⟩

lemma getBit4_permMask4 {p m d : Nat} (hp : p < 24) (hm : m < 16) (hd : d < 4) :
    getBit4 (permMask4 p m) (permFun p d) = getBit4 m d := by
  have h : ∀ p : Fin 24, ∀ m : Fin 16, ∀ d : Fin 4,
      getBit4 (permMask4 p.val m.val) (permFun p.val d.val) = getBit4 m.val d.val := by decide
  exact h ⟨p, hp⟩ ⟨m, hm⟩ ⟨d, hd⟩

lemma getBit4_permMask4_direct {p m d : Nat} (hp : p < 24) (hm : m < 16) (hd : d < 4) :
    getBit4 (permMask4 p m) d = getBit4 m (permInv p d) := by
  have h : ∀ p : Fin 24, ∀ m : Fin 16, ∀ d : Fin 4,
      getBit4 (permMask4 p.val m.val) d.val = getBit4 m.val (permInv p.val d.val) := by decide
  exact h ⟨p, hp⟩ ⟨m, hm⟩ ⟨d, hd⟩

lemma permMask4_eq_zero_iff {p m : Nat} (hp : p < 24) (hm : m < 16) :
    (permMask4 p m != 0) = (m != 0) := by
  have h : ∀ p : Fin 24, ∀ m : Fin 16, (permMask4 p.val m.val != 0) = (m.val != 0) := by decide
  exact h ⟨p, hp⟩ ⟨m, hm⟩

lemma permMask4_zero (p : Nat) (hp : p < 24) : permMask4 p 0 = 0 := by
  have h : ∀ p : Fin 24, permMask4 p.val 0 = 0 := by decide
  exact h ⟨p, hp⟩

lemma getBit4_mkMask4 (b0 b1 b2 b3 : Bool) (d : Fin 4) :
    getBit4 (mkMask4 b0 b1 b2 b3) d.val =
      match d.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases d <;> rfl

lemma mkMask4_eq_permMask4 {p : Nat} (hp : p < 24) (f : Nat → Bool) :
    mkMask4 (f (permInv p 0)) (f (permInv p 1)) (f (permInv p 2)) (f (permInv p 3)) =
      permMask4 p (mkMask4 (f 0) (f 1) (f 2) (f 3)) := by
  unfold permMask4
  have hi : ∀ c : Nat, c < 4 → getBit4 (mkMask4 (f 0) (f 1) (f 2) (f 3)) (permInv p c) = f (permInv p c) := by
    intro c hc
    have hlt : permInv p c < 4 := by
      have h' : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val c.val < 4 := by decide
      exact h' ⟨p, hp⟩ ⟨c, hc⟩
    have hg := getBit4_mkMask4 (f 0) (f 1) (f 2) (f 3) ⟨permInv p c, hlt⟩
    dsimp only at hg
    rw [hg]
    match hval : permInv p c, hlt with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  rw [hi 0 (by decide), hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]

lemma and4_perm_inv {p : Nat} (hp : p < 24) (f : Nat → Bool) :
    (f (permInv p 0) && f (permInv p 1) && f (permInv p 2) && f (permInv p 3)) =
      (f 0 && f 1 && f 2 && f 3) := by
  generalize hb0 : f 0 = b0
  generalize hb1 : f 1 = b1
  generalize hb2 : f 2 = b2
  generalize hb3 : f 3 = b3
  have h : ∀ p : Fin 24, ∀ b0 b1 b2 b3 : Bool,
      let g := fun c : Nat => match c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      (g (permInv p.val 0) && g (permInv p.val 1) && g (permInv p.val 2) && g (permInv p.val 3)) =
        (b0 && b1 && b2 && b3) := by decide
  have hf : ∀ c : Nat, c < 4 → f (permInv p c) =
      (match permInv p c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) := by
    intro c hc
    have hlt : permInv p c < 4 := by
      have h' : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val c.val < 4 := by decide
      exact h' ⟨p, hp⟩ ⟨c, hc⟩
    match hval : permInv p c, hlt with
    | 0, _ => exact hb0
    | 1, _ => exact hb1
    | 2, _ => exact hb2
    | 3, _ => exact hb3
  rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)]
  exact h ⟨p, hp⟩ b0 b1 b2 b3

/-- Shifted single-row DP extension (`D_row[3] = 4`, entries in `[1..5]`). -/
@[inline] def rowExt (y0 y1 y2 : Nat) (dy0 dy1 dy2 : Bool) (d : Nat) : Nat × Nat × Nat × Nat :=
  let d3 := 4
  let d2 := d3 - b2n dy2
  let d1 := d2 - b2n dy1
  let d0 := d1 - b2n dy0
  let r1 := if y0 == d then d0 + 1 else max d1 d0
  let r2 := if y1 == d then d1 + 1 else max d2 r1
  let r3 := if y2 == d then d2 + 1 else max d3 r2
  (d0, r1, r2, r3)

/-- Shifted single-column DP extension (`D_col[4] = 4`, entries in `[0..5]`). -/
@[inline] def colExt (x0 x1 x2 x3 : Nat) (dx0 dx1 dx2 dx3 : Bool) (d : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let d4 := 4
  let d3 := d4 - b2n dx3
  let d2 := d3 - b2n dx2
  let d1 := d2 - b2n dx1
  let d0 := d1 - b2n dx0
  let c1 := if x0 == d then d0 + 1 else max d1 d0
  let c2 := if x1 == d then d1 + 1 else max d2 c1
  let c3 := if x2 == d then d2 + 1 else max d3 c2
  let c4 := if x3 == d then d3 + 1 else max d4 c3
  (d0, c1, c2, c3, c4)

lemma rowExt_perm {p y0 y1 y2 d : Nat} {dy0 dy1 dy2 : Bool}
    (hp : p < 24) (hy0 : y0 ≤ 4) (hy1 : y1 ≤ 4) (hy2 : y2 ≤ 4) (hd : d < 4) :
    rowExt (permFun p y0) (permFun p y1) (permFun p y2) dy0 dy1 dy2 (permFun p d) =
      rowExt y0 y1 y2 dy0 dy1 dy2 d := by
  unfold rowExt
  rw [permFun_beq_iff hp hy0 hd, permFun_beq_iff hp hy1 hd, permFun_beq_iff hp hy2 hd]

lemma colExt_perm {p x0 x1 x2 x3 d : Nat} {dx0 dx1 dx2 dx3 : Bool}
    (hp : p < 24) (hx0 : x0 ≤ 4) (hx1 : x1 ≤ 4) (hx2 : x2 ≤ 4) (hx3 : x3 ≤ 4) (hd : d < 4) :
    colExt (permFun p x0) (permFun p x1) (permFun p x2) (permFun p x3) dx0 dx1 dx2 dx3 (permFun p d) =
      colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 d := by
  unfold colExt
  rw [permFun_beq_iff hp hx0 hd, permFun_beq_iff hp hx1 hd,
      permFun_beq_iff hp hx2 hd, permFun_beq_iff hp hx3 hd]

/-- Mask-closure + leading-1s dead-letter filter on unpacked `RawSt`. -/
def closeRawSt (x0 x1 x2 x3 y0 y1 y2 : Nat)
    (dx0 dx1 dx2 dx3 dy0 dy1 dy2 : Bool) (vm um : Nat) : Option RawSt :=
  let rf0 := (rowExt y0 y1 y2 dy0 dy1 dy2 0).2.2.2 >= 5
  let rf1 := (rowExt y0 y1 y2 dy0 dy1 dy2 1).2.2.2 >= 5
  let rf2 := (rowExt y0 y1 y2 dy0 dy1 dy2 2).2.2.2 >= 5
  let rf3 := (rowExt y0 y1 y2 dy0 dy1 dy2 3).2.2.2 >= 5
  let cf0 := (colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 0).2.2.2.2 >= 5
  let cf1 := (colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 1).2.2.2.2 >= 5
  let cf2 := (colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 2).2.2.2.2 >= 5
  let cf3 := (colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 3).2.2.2.2 >= 5
  let nv0 := getBit4 vm 0 || rf0
  let nv1 := getBit4 vm 1 || rf1
  let nv2 := getBit4 vm 2 || rf2
  let nv3 := getBit4 vm 3 || rf3
  let uNon := um != 0
  let nu0 := uNon && (getBit4 um 0 || cf0 || nv0)
  let nu1 := uNon && (getBit4 um 1 || cf1 || nv1)
  let nu2 := uNon && (getBit4 um 2 || cf2 || nv2)
  let nu3 := uNon && (getBit4 um 3 || cf3 || nv3)
  if (nv0 || nu0 || cf0) && (nv1 || nu1 || cf1) && (nv2 || nu2 || cf2) && (nv3 || nu3 || cf3) then
    none
  else
    let lx0 := dx0
    let lx1 := lx0 && dx1
    let lx2 := lx1 && dx2
    let lx3 := lx2 && dx3
    let ly0 := dy0
    let ly1 := ly0 && dy1
    let ly2 := ly1 && dy2
    some ⟨if lx0 then 4 else x0, if lx1 then 4 else x1, if lx2 then 4 else x2, if lx3 then 4 else x3,
          if ly0 then 4 else y0, if ly1 then 4 else y1, if ly2 then 4 else y2,
          mkMask4 dx0 dx1 dx2 dx3, mkMask3 dy0 dy1 dy2,
          mkMask4 nv0 nv1 nv2 nv3, mkMask4 nu0 nu1 nu2 nu3⟩

@[inline] def closeRaw (x0 x1 x2 x3 y0 y1 y2 : Nat)
    (dx0 dx1 dx2 dx3 dy0 dy1 dy2 : Bool) (vm um : Nat) : Option Nat :=
  (closeRawSt x0 x1 x2 x3 y0 y1 y2 dx0 dx1 dx2 dx3 dy0 dy1 dy2 vm um).map packSt

lemma closeRawSt_valid {x0 x1 x2 x3 y0 y1 y2 vm um : Nat}
    {dx0 dx1 dx2 dx3 dy0 dy1 dy2 : Bool} {s' : RawSt}
    (hx0 : x0 ≤ 4) (hx1 : x1 ≤ 4) (hx2 : x2 ≤ 4) (hx3 : x3 ≤ 4)
    (hy0 : y0 ≤ 4) (hy1 : y1 ≤ 4) (hy2 : y2 ≤ 4)
    (h : closeRawSt x0 x1 x2 x3 y0 y1 y2 dx0 dx1 dx2 dx3 dy0 dy1 dy2 vm um = some s') :
    s'.valid := by
  unfold closeRawSt at h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    simp only [RawSt.valid]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, mkMask4_lt_16 _ _ _ _, mkMask3_lt_8 _ _ _,
      mkMask4_lt_16 _ _ _ _, mkMask4_lt_16 _ _ _ _⟩ <;> split_ifs <;> omega

/-- Unpacked single-step transition of `S**^{red}(4,3)`. -/
def stepRawSt (s : RawSt) (m : Move) : Option RawSt :=
  let dx0 := getBit4 s.dxm 0; let dx1 := getBit4 s.dxm 1
  let dx2 := getBit4 s.dxm 2; let dx3 := getBit4 s.dxm 3
  let dy0 := getBit4 s.dym 0; let dy1 := getBit4 s.dym 1; let dy2 := getBit4 s.dym 2
  let rw0 := rowExt s.y0 s.y1 s.y2 dy0 dy1 dy2 0
  let rw1 := rowExt s.y0 s.y1 s.y2 dy0 dy1 dy2 1
  let rw2 := rowExt s.y0 s.y1 s.y2 dy0 dy1 dy2 2
  let rw3 := rowExt s.y0 s.y1 s.y2 dy0 dy1 dy2 3
  let cl0 := colExt s.x0 s.x1 s.x2 s.x3 dx0 dx1 dx2 dx3 0
  let cl1 := colExt s.x0 s.x1 s.x2 s.x3 dx0 dx1 dx2 dx3 1
  let cl2 := colExt s.x0 s.x1 s.x2 s.x3 dx0 dx1 dx2 dx3 2
  let cl3 := colExt s.x0 s.x1 s.x2 s.x3 dx0 dx1 dx2 dx3 3
  let ve0 := getBit4 s.vm 0 || (rw0.2.2.2 >= 5)
  let ve1 := getBit4 s.vm 1 || (rw1.2.2.2 >= 5)
  let ve2 := getBit4 s.vm 2 || (rw2.2.2.2 >= 5)
  let ve3 := getBit4 s.vm 3 || (rw3.2.2.2 >= 5)
  let veM := mkMask4 ve0 ve1 ve2 ve3
  let cf0 := cl0.2.2.2.2 >= 5
  let cf1 := cl1.2.2.2.2 >= 5
  let cf2 := cl2.2.2.2.2 >= 5
  let cf3 := cl3.2.2.2.2 >= 5
  let ucf0 := getBit4 s.um 0 || cf0
  let ucf1 := getBit4 s.um 1 || cf1
  let ucf2 := getBit4 s.um 2 || cf2
  let ucf3 := getBit4 s.um 3 || cf3
  match m with
  | .down d =>
    let rw := rowExt s.y0 s.y1 s.y2 dy0 dy1 dy2 d.val
    let ve := getBit4 s.vm d.val || (rw.2.2.2 >= 5)
    if ve || rw.2.2.2 != 4 then none
    else closeRawSt s.x1 s.x2 s.x3 d.val s.y0 s.y1 s.y2 dx1 dx2 dx3 false
      (rw.2.1 - rw.1 == 1) (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1)
      veM (mkMask4 (ucf0 || d.val == 0) (ucf1 || d.val == 1) (ucf2 || d.val == 2) (ucf3 || d.val == 3))
  | .right d =>
    let cl := colExt s.x0 s.x1 s.x2 s.x3 dx0 dx1 dx2 dx3 d.val
    if s.um != 0 || cl.2.2.2.2 != 4 || cl.2.2.2.1 >= 4 then none
    else closeRawSt s.x0 s.x1 s.x2 s.x3 s.y1 s.y2 d.val
      (cl.2.1 - cl.1 == 1) (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1)
      dy1 dy2 false
      (mkMask4 (ve0 || d.val == 0) (ve1 || d.val == 1) (ve2 || d.val == 2) (ve3 || d.val == 3)) 0
  | .diag d =>
    let rw := rowExt s.y0 s.y1 s.y2 dy0 dy1 dy2 d.val
    let cl := colExt s.x0 s.x1 s.x2 s.x3 dx0 dx1 dx2 dx3 d.val
    let ve := getBit4 s.vm d.val || (rw.2.2.2 >= 5)
    let ucf := getBit4 s.um d.val || (cl.2.2.2.2 >= 5)
    if ve || ucf || rw.2.2.2 != 4 || cl.2.2.2.2 != 4 then none
    else closeRawSt s.x1 s.x2 s.x3 d.val s.y1 s.y2 d.val
      (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1) true
      (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1) true
      0 0

lemma stepRawSt_valid {s s' : RawSt} {m : Move} (hs : s.valid) (h : stepRawSt s m = some s') :
    s'.valid := by
  rcases hs with ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, _, _, _, _⟩
  unfold stepRawSt at h
  cases m with
  | down d =>
    dsimp only at h; split_ifs at h
    exact closeRawSt_valid hx1 hx2 hx3 (Nat.le_of_lt d.isLt) hy0 hy1 hy2 h
  | right d =>
    dsimp only at h; split_ifs at h
    exact closeRawSt_valid hx0 hx1 hx2 hx3 hy1 hy2 (Nat.le_of_lt d.isLt) h
  | diag d =>
    dsimp only at h; split_ifs at h
    exact closeRawSt_valid hx1 hx2 hx3 (Nat.le_of_lt d.isLt) hy1 hy2 (Nat.le_of_lt d.isLt) h

lemma closeRawSt_perm {p x0 x1 x2 x3 y0 y1 y2 vm um : Nat}
    {dx0 dx1 dx2 dx3 dy0 dy1 dy2 : Bool}
    (hp : p < 24)
    (hx0 : x0 ≤ 4) (hx1 : x1 ≤ 4) (hx2 : x2 ≤ 4) (hx3 : x3 ≤ 4)
    (hy0 : y0 ≤ 4) (hy1 : y1 ≤ 4) (hy2 : y2 ≤ 4)
    (hvm : vm < 16) (hum : um < 16) :
    closeRawSt (permFun p x0) (permFun p x1) (permFun p x2) (permFun p x3)
      (permFun p y0) (permFun p y1) (permFun p y2)
      dx0 dx1 dx2 dx3 dy0 dy1 dy2 (permMask4 p vm) (permMask4 p um) =
    (closeRawSt x0 x1 x2 x3 y0 y1 y2 dx0 dx1 dx2 dx3 dy0 dy1 dy2 vm um).map (applyPermSt p) := by
  unfold closeRawSt
  have hinv_lt : ∀ c : Nat, c < 4 → permInv p c < 4 := by
    intro c hc
    have h' : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val c.val < 4 := by decide
    exact h' ⟨p, hp⟩ ⟨c, hc⟩
  have hrf : ∀ c : Nat, c < 4 →
      (rowExt (permFun p y0) (permFun p y1) (permFun p y2) dy0 dy1 dy2 c).2.2.2 =
      (rowExt y0 y1 y2 dy0 dy1 dy2 (permInv p c)).2.2.2 := by
    intro c hc
    conv_lhs => rw [← permFun_permInv hp hc]
    rw [rowExt_perm hp hy0 hy1 hy2 (hinv_lt c hc)]
  have hcf : ∀ c : Nat, c < 4 →
      (colExt (permFun p x0) (permFun p x1) (permFun p x2) (permFun p x3) dx0 dx1 dx2 dx3 c).2.2.2.2 =
      (colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 (permInv p c)).2.2.2.2 := by
    intro c hc
    conv_lhs => rw [← permFun_permInv hp hc]
    rw [colExt_perm hp hx0 hx1 hx2 hx3 (hinv_lt c hc)]
  have hvbit : ∀ c : Nat, c < 4 → getBit4 (permMask4 p vm) c = getBit4 vm (permInv p c) :=
    fun c hc => getBit4_permMask4_direct hp hvm hc
  have hubit : ∀ c : Nat, c < 4 → getBit4 (permMask4 p um) c = getBit4 um (permInv p c) :=
    fun c hc => getBit4_permMask4_direct hp hum hc
  have hunon : (permMask4 p um != 0) = (um != 0) := permMask4_eq_zero_iff hp hum
  dsimp only
  rw [hrf 0 (by decide), hrf 1 (by decide), hrf 2 (by decide), hrf 3 (by decide),
      hcf 0 (by decide), hcf 1 (by decide), hcf 2 (by decide), hcf 3 (by decide),
      hvbit 0 (by decide), hvbit 1 (by decide), hvbit 2 (by decide), hvbit 3 (by decide),
      hubit 0 (by decide), hubit 1 (by decide), hubit 2 (by decide), hubit 3 (by decide), hunon]
  set fV : Nat → Bool := fun c => getBit4 vm c || decide ((rowExt y0 y1 y2 dy0 dy1 dy2 c).2.2.2 ≥ 5)
  set fC : Nat → Bool := fun c => decide ((colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 c).2.2.2.2 ≥ 5)
  set fU : Nat → Bool := fun c => (um != 0) && (getBit4 um c || fC c || fV c)
  have hcond :
      ((fV (permInv p 0) || fU (permInv p 0) || fC (permInv p 0)) &&
       (fV (permInv p 1) || fU (permInv p 1) || fC (permInv p 1)) &&
       (fV (permInv p 2) || fU (permInv p 2) || fC (permInv p 2)) &&
       (fV (permInv p 3) || fU (permInv p 3) || fC (permInv p 3))) =
      ((fV 0 || fU 0 || fC 0) && (fV 1 || fU 1 || fC 1) &&
       (fV 2 || fU 2 || fC 2) && (fV 3 || fU 3 || fC 3)) :=
    and4_perm_inv hp (fun c => fV c || fU c || fC c)
  change (if ((fV (permInv p 0) || fU (permInv p 0) || fC (permInv p 0)) &&
              (fV (permInv p 1) || fU (permInv p 1) || fC (permInv p 1)) &&
              (fV (permInv p 2) || fU (permInv p 2) || fC (permInv p 2)) &&
              (fV (permInv p 3) || fU (permInv p 3) || fC (permInv p 3))) = true then none
          else some _) =
         Option.map (applyPermSt p)
           (if ((fV 0 || fU 0 || fC 0) && (fV 1 || fU 1 || fC 1) &&
                (fV 2 || fU 2 || fC 2) && (fV 3 || fU 3 || fC 3)) = true then none
            else some _)
  rw [hcond]
  by_cases hfull : ((fV 0 || fU 0 || fC 0) && (fV 1 || fU 1 || fC 1) &&
      (fV 2 || fU 2 || fC 2) && (fV 3 || fU 3 || fC 3)) = true
  · simp only [hfull, ↓reduceIte, Option.map_none]
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
    unfold applyPermSt
    have h4 : ∀ (b : Bool) (c : Nat), (if b = true then 4 else permFun p c) = permFun p (if b = true then 4 else c) := by
      intro b c; cases b <;> simp [permFun_four hp]
    rw [RawSt.mk.injEq]
    exact ⟨h4 _ _, h4 _ _, h4 _ _, h4 _ _, h4 _ _, h4 _ _, h4 _ _, rfl, rfl,
      mkMask4_eq_permMask4 hp fV, mkMask4_eq_permMask4 hp fU⟩

lemma stepRawSt_perm {p : Nat} {s : RawSt} {m : Move} (hp : p < 24) (hs : s.valid) :
    stepRawSt (applyPermSt p s) (applyPermMove p m) = (stepRawSt s m).map (applyPermSt p) := by
  rcases hs with ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, hdx, hdy, hvm, hum⟩
  have hinv_lt : ∀ c : Nat, c < 4 → permInv p c < 4 := by
    intro c hc
    have h' : ∀ p : Fin 24, ∀ c : Fin 4, permInv p.val c.val < 4 := by decide
    exact h' ⟨p, hp⟩ ⟨c, hc⟩
  have hrf : ∀ c : Nat, c < 4 →
      (rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2)
        (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c).2.2.2 =
      (rowExt s.y0 s.y1 s.y2
        (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) (permInv p c)).2.2.2 := by
    intro c hc
    conv_lhs => rw [← permFun_permInv hp hc]
    rw [rowExt_perm hp hy0 hy1 hy2 (hinv_lt c hc)]
  have hcf : ∀ c : Nat, c < 4 →
      (colExt (permFun p s.x0) (permFun p s.x1) (permFun p s.x2) (permFun p s.x3)
        (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) c).2.2.2.2 =
      (colExt s.x0 s.x1 s.x2 s.x3
        (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) (permInv p c)).2.2.2.2 := by
    intro c hc
    conv_lhs => rw [← permFun_permInv hp hc]
    rw [colExt_perm hp hx0 hx1 hx2 hx3 (hinv_lt c hc)]
  cases m with
  | down d =>
    unfold stepRawSt applyPermMove; conv_lhs => unfold applyPermSt
    dsimp only
    have hpf : (permFin p d).val = permFun p d.val := by simp [permFin, hp]
    rw [hpf, rowExt_perm hp hy0 hy1 hy2 d.isLt, getBit4_permMask4 hp hvm d.isLt]
    by_cases hguard : (getBit4 s.vm d.val || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0)
        (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.2 ≥ 5) ||
        (rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.2 != 4) = true
    · simp [hguard]
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      have hveM :
          mkMask4
            (getBit4 (permMask4 p s.vm) 0 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 0).2.2.2 ≥ 5))
            (getBit4 (permMask4 p s.vm) 1 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 1).2.2.2 ≥ 5))
            (getBit4 (permMask4 p s.vm) 2 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 2).2.2.2 ≥ 5))
            (getBit4 (permMask4 p s.vm) 3 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 3).2.2.2 ≥ 5)) =
          permMask4 p (mkMask4
            (getBit4 s.vm 0 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 0).2.2.2 ≥ 5))
            (getBit4 s.vm 1 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 1).2.2.2 ≥ 5))
            (getBit4 s.vm 2 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 2).2.2.2 ≥ 5))
            (getBit4 s.vm 3 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 3).2.2.2 ≥ 5))) := by
        rw [hrf 0 (by decide), hrf 1 (by decide), hrf 2 (by decide), hrf 3 (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            getBit4_permMask4_direct hp hvm (by decide)]
        exact mkMask4_eq_permMask4 hp (fun c => getBit4 s.vm c || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c).2.2.2 ≥ 5))
      have huM :
          mkMask4
            (getBit4 (permMask4 p s.um) 0 || decide ((colExt (permFun p s.x0) (permFun p s.x1) (permFun p s.x2) (permFun p s.x3) (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 0).2.2.2.2 ≥ 5) || (permFun p d.val == 0))
            (getBit4 (permMask4 p s.um) 1 || decide ((colExt (permFun p s.x0) (permFun p s.x1) (permFun p s.x2) (permFun p s.x3) (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 1).2.2.2.2 ≥ 5) || (permFun p d.val == 1))
            (getBit4 (permMask4 p s.um) 2 || decide ((colExt (permFun p s.x0) (permFun p s.x1) (permFun p s.x2) (permFun p s.x3) (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 2).2.2.2.2 ≥ 5) || (permFun p d.val == 2))
            (getBit4 (permMask4 p s.um) 3 || decide ((colExt (permFun p s.x0) (permFun p s.x1) (permFun p s.x2) (permFun p s.x3) (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 3).2.2.2.2 ≥ 5) || (permFun p d.val == 3)) =
          permMask4 p (mkMask4
            (getBit4 s.um 0 || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 0).2.2.2.2 ≥ 5) || (d.val == 0))
            (getBit4 s.um 1 || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 1).2.2.2.2 ≥ 5) || (d.val == 1))
            (getBit4 s.um 2 || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 2).2.2.2.2 ≥ 5) || (d.val == 2))
            (getBit4 s.um 3 || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) 3).2.2.2.2 ≥ 5) || (d.val == 3))) := by
        have heq : ∀ c : Nat, c < 4 → (permFun p d.val == c) = (d.val == permInv p c) := by
          intro c hc
          conv_lhs => rw [← permFun_permInv hp hc]
          exact permFun_beq_iff hp (Nat.le_of_lt d.isLt) (hinv_lt c hc)
        rw [hcf 0 (by decide), hcf 1 (by decide), hcf 2 (by decide), hcf 3 (by decide),
            getBit4_permMask4_direct hp hum (by decide),
            getBit4_permMask4_direct hp hum (by decide),
            getBit4_permMask4_direct hp hum (by decide),
            getBit4_permMask4_direct hp hum (by decide),
            heq 0 (by decide), heq 1 (by decide), heq 2 (by decide), heq 3 (by decide)]
        exact mkMask4_eq_permMask4 hp (fun c => getBit4 s.um c || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) c).2.2.2.2 ≥ 5) || (d.val == c))
      rw [hveM, huM]
      exact closeRawSt_perm hp hx1 hx2 hx3 (Nat.le_of_lt d.isLt) hy0 hy1 hy2
        (mkMask4_lt_16 _ _ _ _) (mkMask4_lt_16 _ _ _ _)
  | right d =>
    unfold stepRawSt applyPermMove; conv_lhs => unfold applyPermSt
    dsimp only
    have hpf : (permFin p d).val = permFun p d.val := by simp [permFin, hp]
    rw [hpf, colExt_perm hp hx0 hx1 hx2 hx3 d.isLt, permMask4_eq_zero_iff hp hum]
    by_cases hguard : (s.um != 0 ||
        (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.2 != 4 ||
        decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.1 ≥ 4)) = true
    · simp [hguard]
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      have hveM :
          mkMask4
            (getBit4 (permMask4 p s.vm) 0 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 0).2.2.2 ≥ 5) || (permFun p d.val == 0))
            (getBit4 (permMask4 p s.vm) 1 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 1).2.2.2 ≥ 5) || (permFun p d.val == 1))
            (getBit4 (permMask4 p s.vm) 2 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 2).2.2.2 ≥ 5) || (permFun p d.val == 2))
            (getBit4 (permMask4 p s.vm) 3 || decide ((rowExt (permFun p s.y0) (permFun p s.y1) (permFun p s.y2) (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 3).2.2.2 ≥ 5) || (permFun p d.val == 3)) =
          permMask4 p (mkMask4
            (getBit4 s.vm 0 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 0).2.2.2 ≥ 5) || (d.val == 0))
            (getBit4 s.vm 1 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 1).2.2.2 ≥ 5) || (d.val == 1))
            (getBit4 s.vm 2 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 2).2.2.2 ≥ 5) || (d.val == 2))
            (getBit4 s.vm 3 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 3).2.2.2 ≥ 5) || (d.val == 3))) := by
        have heq : ∀ c : Nat, c < 4 → (permFun p d.val == c) = (d.val == permInv p c) := by
          intro c hc
          conv_lhs => rw [← permFun_permInv hp hc]
          exact permFun_beq_iff hp (Nat.le_of_lt d.isLt) (hinv_lt c hc)
        rw [hrf 0 (by decide), hrf 1 (by decide), hrf 2 (by decide), hrf 3 (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            getBit4_permMask4_direct hp hvm (by decide),
            heq 0 (by decide), heq 1 (by decide), heq 2 (by decide), heq 3 (by decide)]
        exact mkMask4_eq_permMask4 hp (fun c => getBit4 s.vm c || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c).2.2.2 ≥ 5) || (d.val == c))
      rw [hveM]
      have hz := permMask4_zero p hp
      simpa [hz] using closeRawSt_perm
        (vm := mkMask4
          (getBit4 s.vm 0 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 0).2.2.2 ≥ 5) || (d.val == 0))
          (getBit4 s.vm 1 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 1).2.2.2 ≥ 5) || (d.val == 1))
          (getBit4 s.vm 2 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 2).2.2.2 ≥ 5) || (d.val == 2))
          (getBit4 s.vm 3 || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) 3).2.2.2 ≥ 5) || (d.val == 3)))
        (um := 0)
        (dx0 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.1 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).1 == 1)
        (dx1 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.1 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.1 == 1)
        (dx2 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.1 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.1 == 1)
        (dx3 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.2 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.1 == 1)
        (dy0 := getBit4 s.dym 1) (dy1 := getBit4 s.dym 2) (dy2 := false)
        hp hx0 hx1 hx2 hx3 hy1 hy2 (Nat.le_of_lt d.isLt)
        (mkMask4_lt_16 _ _ _ _) (by decide)
  | diag d =>
    unfold stepRawSt applyPermMove; conv_lhs => unfold applyPermSt
    dsimp only
    have hpf : (permFin p d).val = permFun p d.val := by simp [permFin, hp]
    rw [hpf, rowExt_perm hp hy0 hy1 hy2 d.isLt, colExt_perm hp hx0 hx1 hx2 hx3 d.isLt,
        getBit4_permMask4 hp hvm d.isLt, getBit4_permMask4 hp hum d.isLt]
    by_cases hguard : (getBit4 s.vm d.val || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0)
        (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.2 ≥ 5) ||
        (getBit4 s.um d.val || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1)
          (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.2 ≥ 5)) ||
        (rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.2 != 4 ||
        (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.2 != 4) = true
    · simp [hguard]
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      have hz := permMask4_zero p hp
      have hcl := closeRawSt_perm
        (dx0 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.1 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.1 == 1)
        (dx1 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.1 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.1 == 1)
        (dx2 := (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.2 - (colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val).2.2.2.1 == 1)
        (dx3 := true)
        (dy0 := (rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.1 - (rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.1 == 1)
        (dy1 := (rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.2 - (rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val).2.2.1 == 1)
        (dy2 := true)
        hp hx1 hx2 hx3 (Nat.le_of_lt d.isLt) hy1 hy2 (Nat.le_of_lt d.isLt)
        (show (0 : Nat) < 16 by decide) (show (0 : Nat) < 16 by decide)
      simpa [hz] using hcl

/-- Initial prefix-padded state `q_0^* = (4,4,4,4, 4,4,4, dx=1111, dy=111, V=0, U=0)`. -/
def startSt : RawSt := ⟨4, 4, 4, 4, 4, 4, 4, 15, 7, 0, 0⟩

lemma startSt_valid : startSt.valid := by
  unfold startSt RawSt.valid
  simp only []
  omega

end ChvatalSankoff31b

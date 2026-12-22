module

public import ChvatalSankoff31b.LcsProps
public import ChvatalSankoff31b.Automaton

@[expose] public section

namespace ChvatalSankoff31b

/-!
# Covering Invariant for `S**^{red}(4,3)`

Proves that for every pair of strings `X, Y : List (Fin 4)` and every `1 ≤ ℓ ≤ lcsLen X Y`,
there exists a forward walk `ms : List Move` such that:
- `countDiags ms = ℓ`,
- `movesToXY ms = (X.take i*, Y.take j*)` for some `i* ≤ X.length, j* ≤ Y.length`,
- starting from `startSt`, `stepRawSt` accepts every step of `ms`.
-/

/-- Prefix DP table `dpL Xt Yt a b := lcsLen (Xt.take a) (Yt.take b)`. -/
noncomputable def dpL (Xt Yt : List (Fin 4)) (a b : Nat) : Nat :=
  lcsLen (Xt.take a) (Yt.take b)

lemma take_succ_eq_append {L : List (Fin 4)} {k : Nat} (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] :=
  List.take_add_one.trans (by simp [List.getElem?_eq_getElem hk])

lemma dpL_mono {Xt Yt : List (Fin 4)} {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    dpL Xt Yt a₁ b₁ ≤ dpL Xt Yt a₂ b₂ :=
  lcsLen_mono (List.take_sublist_take_left ha) (List.take_sublist_take_left hb)

lemma dpL_succ_left_le {Xt Yt : List (Fin 4)} {a b : Nat} (ha : a < Xt.length) :
    dpL Xt Yt (a + 1) b ≤ dpL Xt Yt a b + 1 := by
  unfold dpL
  rw [take_succ_eq_append ha]
  exact lcsLen_concat_le_succ_left Xt[a] _ _

lemma dpL_succ_right_le {Xt Yt : List (Fin 4)} {a b : Nat} (hb : b < Yt.length) :
    dpL Xt Yt a (b + 1) ≤ dpL Xt Yt a b + 1 := by
  unfold dpL
  rw [take_succ_eq_append hb]
  exact lcsLen_concat_le_succ_right Yt[b] _ _

lemma dpL_diag_of_strict {Xt Yt : List (Fin 4)} {a b : Nat}
    (ha : a < Xt.length) (hb : b < Yt.length)
    (h1 : dpL Xt Yt a (b + 1) < dpL Xt Yt (a + 1) (b + 1))
    (h2 : dpL Xt Yt (a + 1) b < dpL Xt Yt (a + 1) (b + 1)) :
    Xt[a] = Yt[b] ∧ dpL Xt Yt (a + 1) (b + 1) = dpL Xt Yt a b + 1 := by
  unfold dpL at h1 h2 ⊢
  rw [take_succ_eq_append ha, take_succ_eq_append hb] at h1 h2 ⊢
  exact lcsLen_diag_of_strict h1 h2

/-- Minimal prefix endpoint `(i*, j*)` attaining LCS `ℓ ≥ 1`. -/
lemma exists_minimal_diag {X Y : List (Fin 4)} {ℓ : Nat}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ lcsLen X Y) :
    ∃ i j : Nat, 1 ≤ i ∧ i ≤ X.length ∧ 1 ≤ j ∧ j ≤ Y.length ∧
      lcsLen (X.take i) (Y.take j) = ℓ ∧
      lcsLen (X.take (i - 1)) (Y.take j) < ℓ ∧
      lcsLen (X.take i) (Y.take (j - 1)) < ℓ := by
  classical
  have hexI : ∃ i, ℓ ≤ lcsLen (X.take i) Y := ⟨X.length, by simpa using hℓ⟩
  let i := Nat.find hexI
  have hi_spec : ℓ ≤ lcsLen (X.take i) Y := Nat.find_spec hexI
  have hi_le : i ≤ X.length := Nat.find_min' hexI (by simpa using hℓ)
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    rw [hi0] at hi_spec
    simp [lcsLen_nil_left] at hi_spec
    omega
  have hi_prev : lcsLen (X.take (i - 1)) Y < ℓ :=
    Nat.lt_of_not_ge (Nat.find_min hexI (by omega))
  have hexJ : ∃ j, ℓ ≤ lcsLen (X.take i) (Y.take j) := ⟨Y.length, by simpa using hi_spec⟩
  let j := Nat.find hexJ
  have hj_spec : ℓ ≤ lcsLen (X.take i) (Y.take j) := Nat.find_spec hexJ
  have hj_le : j ≤ Y.length := Nat.find_min' hexJ (by simpa using hi_spec)
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_spec
    simp [lcsLen_nil_right] at hj_spec
    omega
  have hj_prev : lcsLen (X.take i) (Y.take (j - 1)) < ℓ :=
    Nat.lt_of_not_ge (Nat.find_min hexJ (by omega))
  have hup : lcsLen (X.take (i - 1)) (Y.take j) < ℓ :=
    lt_of_le_of_lt (lcsLen_mono (List.Sublist.refl _) (List.take_sublist j Y)) hi_prev
  have heq : lcsLen (X.take i) (Y.take j) = ℓ := by
    have hstep : lcsLen (X.take i) (Y.take j) ≤ lcsLen (X.take i) (Y.take (j - 1)) + 1 := by
      have hj1 : j = (j - 1) + 1 := by omega
      have hlt : j - 1 < Y.length := by omega
      conv_lhs => rw [hj1, take_succ_eq_append hlt]
      exact lcsLen_concat_le_succ_right Y[j - 1] _ _
    omega
  exact ⟨i, j, hi_pos, hi_le, hj_pos, hj_le, heq, hup, hj_prev⟩

/-- Extract the `X` and `Y` strings consumed by a sequence of `Move`s. -/
def movesToXY : List Move → List (Fin 4) × List (Fin 4)
  | [] => ([], [])
  | .down d :: rest =>
    let (xs, ys) := movesToXY rest
    (d :: xs, ys)
  | .right d :: rest =>
    let (xs, ys) := movesToXY rest
    (xs, d :: ys)
  | .diag d :: rest =>
    let (xs, ys) := movesToXY rest
    (d :: xs, d :: ys)

def countDiags : List Move → Nat
  | [] => 0
  | .diag _ :: rest => countDiags rest + 1
  | _ :: rest => countDiags rest

def totalCharCost : List Move → Nat
  | [] => 0
  | m :: rest => m.charCost + totalCharCost rest

lemma movesToXY_lengths (ms : List Move) :
    (movesToXY ms).1.length + (movesToXY ms).2.length = totalCharCost ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp only [movesToXY, totalCharCost, Move.charCost, List.length_cons] <;> omega

lemma movesToXY_append (m₁ m₂ : List Move) :
    movesToXY (m₁ ++ m₂) = ((movesToXY m₁).1 ++ (movesToXY m₂).1, (movesToXY m₁).2 ++ (movesToXY m₂).2) := by
  induction m₁ with
  | nil => simp [movesToXY]
  | cons m rest ih =>
    cases m <;> simp [movesToXY, ih]

lemma countDiags_append (m₁ m₂ : List Move) :
    countDiags (m₁ ++ m₂) = countDiags m₁ + countDiags m₂ := by
  induction m₁ with
  | nil => simp [countDiags]
  | cons m rest ih =>
    cases m with
    | down _ => simp [countDiags, ih]
    | right _ => simp [countDiags, ih]
    | diag _ => simp [countDiags, ih]; omega

/-- Inductive specification of a canonical UP-first forward walk on `(Xt, Yt)`
starting at `(a, b)` and ending at `(a', b')`. -/
inductive CanonWalk (Xt Yt : List (Fin 4)) : Nat → Nat → Nat → Nat → List Move → Prop where
  | nil (a b : Nat) : CanonWalk Xt Yt a b a b []
  | down {a b a' b' : Nat} {d : Fin 4} {rest : List Move}
      (ha : a < Xt.length) (hch : Xt[a] = d)
      (hL : dpL Xt Yt (a + 1) b = dpL Xt Yt a b)
      (hrest : CanonWalk Xt Yt (a + 1) b a' b' rest) :
      CanonWalk Xt Yt a b a' b' (.down d :: rest)
  | right {a b a' b' : Nat} {d : Fin 4} {rest : List Move}
      (hb : b < Yt.length) (hch : Yt[b] = d)
      (hL : dpL Xt Yt a (b + 1) = dpL Xt Yt a b)
      (hup : dpL Xt Yt (a - 1) (b + 1) < dpL Xt Yt a (b + 1))
      (hrest : CanonWalk Xt Yt a (b + 1) a' b' rest) :
      CanonWalk Xt Yt a b a' b' (.right d :: rest)
  | diag {a b a' b' : Nat} {c : Fin 4} {rest : List Move}
      (ha : a < Xt.length) (hb : b < Yt.length)
      (hchX : Xt[a] = c) (hchY : Yt[b] = c)
      (hLx : dpL Xt Yt (a + 1) b = dpL Xt Yt a b)
      (hLy : dpL Xt Yt a (b + 1) = dpL Xt Yt a b)
      (hLd : dpL Xt Yt (a + 1) (b + 1) = dpL Xt Yt a b + 1)
      (hrest : CanonWalk Xt Yt (a + 1) (b + 1) a' b' rest) :
      CanonWalk Xt Yt a b a' b' (.diag c :: rest)

lemma canonWalk_append {Xt Yt : List (Fin 4)} {a b a₁ b₁ a₂ b₂ : Nat} {m₁ m₂ : List Move}
    (h1 : CanonWalk Xt Yt a b a₁ b₁ m₁) (h2 : CanonWalk Xt Yt a₁ b₁ a₂ b₂ m₂) :
    CanonWalk Xt Yt a b a₂ b₂ (m₁ ++ m₂) := by
  induction h1 with
  | nil => exact h2
  | down ha hch hL _ ih => exact .down ha hch hL (ih h2)
  | right hb hch hL hup _ ih => exact .right hb hch hL hup (ih h2)
  | diag ha hb hx hy hLx hLy hLd _ ih => exact .diag ha hb hx hy hLx hLy hLd (ih h2)

lemma canonWalk_diags {Xt Yt : List (Fin 4)} {a b a' b' : Nat} {ms : List Move}
    (hw : CanonWalk Xt Yt a b a' b' ms) :
    dpL Xt Yt a' b' = dpL Xt Yt a b + countDiags ms := by
  induction hw with
  | nil => simp [countDiags]
  | down _ _ hL _ ih => simp only [countDiags]; omega
  | right _ _ hL _ _ ih => simp only [countDiags]; omega
  | diag _ _ _ _ _ _ hLd _ ih => simp only [countDiags]; omega

lemma canonWalk_reconstruct {Xt Yt : List (Fin 4)} {a b a' b' : Nat} {ms : List Move}
    (hw : CanonWalk Xt Yt a b a' b' ms) :
    Xt.take a ++ (movesToXY ms).1 = Xt.take a' ∧
    Yt.take b ++ (movesToXY ms).2 = Yt.take b' := by
  induction hw with
  | nil => simp [movesToXY]
  | @down a b a' b' d rest ha hch _ _ ih =>
    simp only [movesToXY]
    constructor
    · rw [← ih.1, take_succ_eq_append ha, hch, List.append_assoc, List.singleton_append]
    · exact ih.2
  | @right a b a' b' d rest hb hch _ _ _ ih =>
    simp only [movesToXY]
    constructor
    · exact ih.1
    · rw [← ih.2, take_succ_eq_append hb, hch, List.append_assoc, List.singleton_append]
  | @diag a b a' b' c rest ha hb hchX hchY _ _ _ _ ih =>
    simp only [movesToXY]
    constructor
    · rw [← ih.1, take_succ_eq_append ha, hchX, List.append_assoc, List.singleton_append]
    · rw [← ih.2, take_succ_eq_append hb, hchY, List.append_assoc, List.singleton_append]

/-- Every `(a, b)` with `4 ≤ a ≤ Xt.length`, `4 ≤ b ≤ Yt.length` on `Xt = 0^4 ++ X`, `Yt = 0^4 ++ Y`
has a canonical UP-first walk from `(4, 4)` to `(a, b)`. -/
lemma exists_canonWalk_from_four {X Y : List (Fin 4)} :
    ∀ k : Nat, ∀ a b : Nat, (a - 4) + (b - 4) = k →
      4 ≤ a → a ≤ (List.replicate 4 (0 : Fin 4) ++ X).length →
      4 ≤ b → b ≤ (List.replicate 4 (0 : Fin 4) ++ Y).length →
      ∃ ms : List Move, CanonWalk (List.replicate 4 0 ++ X) (List.replicate 4 0 ++ Y) 4 4 a b ms := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hk ha4 haLen hb4 hbLen
    set Xt := List.replicate 4 (0 : Fin 4) ++ X
    set Yt := List.replicate 4 (0 : Fin 4) ++ Y
    by_cases h0 : k = 0
    · have ha : a = 4 := by omega
      have hb : b = 4 := by omega
      subst ha; subst hb
      exact ⟨[], .nil 4 4⟩
    · by_cases hup : dpL Xt Yt a b = dpL Xt Yt (a - 1) b
      · have ha_gt : 4 < a := by
          by_contra hle
          have ha_eq : a = 4 := by omega
          subst ha_eq
          have h4 : dpL Xt Yt 4 b = 4 := by
            unfold dpL; rw [lcsLen_replicate_prefix_left (h := 4) (Nat.le_refl 4), Nat.min_eq_left hb4]
          have h3 : dpL Xt Yt 3 b = 3 := by
            unfold dpL; rw [lcsLen_replicate_prefix_left (h := 4) (by omega), Nat.min_eq_left (by omega)]
          simp only [Nat.reduceSub] at hup; omega
        obtain ⟨ms, hms⟩ := ih (k - 1) (by omega) (a - 1) b (by omega) (by omega) (by omega) hb4 hbLen
        have ha_eq : (a - 1) + 1 = a := by omega
        have hlt_a : a - 1 < Xt.length := by omega
        let ch := Xt[a - 1]'hlt_a
        have hstep : CanonWalk Xt Yt (a - 1) b ((a - 1) + 1) b [.down ch] :=
          .down hlt_a rfl (by rw [ha_eq]; exact hup) (.nil _ _)
        rw [ha_eq] at hstep
        exact ⟨ms ++ [.down ch], canonWalk_append hms hstep⟩
      · by_cases hleft : dpL Xt Yt a b = dpL Xt Yt a (b - 1)
        · have hb_gt : 4 < b := by
            by_contra hle
            have hb_eq : b = 4 := by omega
            subst hb_eq
            have h4 : dpL Xt Yt a 4 = 4 := by
              unfold dpL; rw [lcsLen_replicate_prefix_right (h := 4) (Nat.le_refl 4), Nat.min_eq_right ha4]
            have h3 : dpL Xt Yt a 3 = 3 := by
              unfold dpL; rw [lcsLen_replicate_prefix_right (h := 4) (by omega), Nat.min_eq_right (by omega)]
            simp only [Nat.reduceSub] at hleft; omega
          obtain ⟨ms, hms⟩ := ih (k - 1) (by omega) a (b - 1) (by omega) ha4 haLen (by omega) (by omega)
          have hb_eq : (b - 1) + 1 = b := by omega
          have hlt_b : b - 1 < Yt.length := by omega
          have hup_lt : dpL Xt Yt (a - 1) b < dpL Xt Yt a b := by
            have hle := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := a - 1) (a₂ := a) (b₁ := b) (b₂ := b)
              (by omega) (Nat.le_refl b)
            omega
          let ch := Yt[b - 1]'hlt_b
          have hstep : CanonWalk Xt Yt a (b - 1) a ((b - 1) + 1) [.right ch] :=
            .right hlt_b rfl (by rw [hb_eq]; exact hleft) (by rw [hb_eq]; exact hup_lt) (.nil _ _)
          rw [hb_eq] at hstep
          exact ⟨ms ++ [.right ch], canonWalk_append hms hstep⟩
        · have ha_gt : 4 < a := by
            by_contra hle
            have ha_eq : a = 4 := by omega
            subst ha_eq
            have h4b : dpL Xt Yt 4 b = 4 := by
              unfold dpL; rw [lcsLen_replicate_prefix_left (h := 4) (Nat.le_refl 4), Nat.min_eq_left hb4]
            have h4b1 : dpL Xt Yt 4 (b - 1) = 4 := by
              unfold dpL; rw [lcsLen_replicate_prefix_left (h := 4) (Nat.le_refl 4), Nat.min_eq_left (by omega)]
            omega
          have hb_gt : 4 < b := by
            by_contra hle
            have hb_eq : b = 4 := by omega
            subst hb_eq
            have ha4' : dpL Xt Yt a 4 = 4 := by
              unfold dpL; rw [lcsLen_replicate_prefix_right (h := 4) (Nat.le_refl 4), Nat.min_eq_right ha4]
            have ha14 : dpL Xt Yt (a - 1) 4 = 4 := by
              unfold dpL; rw [lcsLen_replicate_prefix_right (h := 4) (Nat.le_refl 4), Nat.min_eq_right (by omega)]
            omega
          have ha_eq : (a - 1) + 1 = a := by omega
          have hb_eq : (b - 1) + 1 = b := by omega
          have hlt_a : a - 1 < Xt.length := by omega
          have hlt_b : b - 1 < Yt.length := by omega
          have hlt1 : dpL Xt Yt (a - 1) b < dpL Xt Yt a b := by
            have hle := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := a - 1) (a₂ := a) (b₁ := b) (b₂ := b)
              (by omega) (Nat.le_refl b)
            omega
          have hlt2 : dpL Xt Yt a (b - 1) < dpL Xt Yt a b := by
            have hle := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := a) (a₂ := a) (b₁ := b - 1) (b₂ := b)
              (Nat.le_refl a) (by omega)
            omega
          have hdiag := dpL_diag_of_strict (Xt := Xt) (Yt := Yt) (a := a - 1) (b := b - 1)
            hlt_a hlt_b (by rw [ha_eq, hb_eq]; exact hlt1) (by rw [ha_eq, hb_eq]; exact hlt2)
          have hLx : dpL Xt Yt a (b - 1) = dpL Xt Yt (a - 1) (b - 1) := by
            have h1 := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := a - 1) (a₂ := a) (b₁ := b - 1) (b₂ := b - 1)
              (by omega) (Nat.le_refl _)
            rw [ha_eq, hb_eq] at hdiag
            omega
          have hLy : dpL Xt Yt (a - 1) b = dpL Xt Yt (a - 1) (b - 1) := by
            have h1 := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := a - 1) (a₂ := a - 1) (b₁ := b - 1) (b₂ := b)
              (Nat.le_refl _) (by omega)
            rw [ha_eq, hb_eq] at hdiag
            omega
          obtain ⟨ms, hms⟩ := ih (k - 2) (by omega) (a - 1) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          let ch := Xt[a - 1]'hlt_a
          have hstep : CanonWalk Xt Yt (a - 1) (b - 1) ((a - 1) + 1) ((b - 1) + 1) [.diag ch] :=
            .diag hlt_a hlt_b rfl hdiag.1.symm
              (by rw [ha_eq]; exact hLx) (by rw [hb_eq]; exact hLy)
              hdiag.2 (.nil _ _)
          rw [ha_eq, hb_eq] at hstep
          exact ⟨ms ++ [.diag ch], canonWalk_append hms hstep⟩

/-- A `CanonWalk` that has at least one `.diag` step guarantees a future `.diag` letter `c*`
in the current constant-`L` segment. -/
def HasFutureDiag (Xt Yt : List (Fin 4)) (a b : Nat) : Prop :=
  ∃ c : Fin 4,
    lcsLen (Xt.take a ++ [c]) (Yt.take b) ≤ dpL Xt Yt a b ∧
    lcsLen (Xt.take a) (Yt.take b ++ [c]) ≤ dpL Xt Yt a b

lemma hasFutureDiag_of_canonWalk {Xt Yt : List (Fin 4)} {a b a' b' : Nat} {ms : List Move}
    (hw : CanonWalk Xt Yt a b a' b' ms) (hdiag : 1 ≤ countDiags ms) :
    HasFutureDiag Xt Yt a b := by
  induction hw with
  | nil => simp [countDiags] at hdiag
  | @down a b a' b' d rest ha hch hL _ ih =>
    simp only [countDiags] at hdiag
    obtain ⟨c, hcx, hcy⟩ := ih hdiag
    refine ⟨c, ?_, ?_⟩
    · have hsub : (Xt.take a ++ [c]).Sublist (Xt.take (a + 1) ++ [c]) :=
        (List.take_sublist_take_left (Nat.le_succ a)).append (List.Sublist.refl [c])
      have hm := lcsLen_mono hsub (List.Sublist.refl (Yt.take b))
      omega
    · have hsub : (Xt.take a).Sublist (Xt.take (a + 1)) :=
        List.take_sublist_take_left (Nat.le_succ a)
      have hm := lcsLen_mono hsub (List.Sublist.refl (Yt.take b ++ [c]))
      omega
  | @right a b a' b' d rest hb hch hL _ _ ih =>
    simp only [countDiags] at hdiag
    obtain ⟨c, hcx, hcy⟩ := ih hdiag
    refine ⟨c, ?_, ?_⟩
    · have hsub : (Yt.take b).Sublist (Yt.take (b + 1)) :=
        List.take_sublist_take_left (Nat.le_succ b)
      have hm := lcsLen_mono (List.Sublist.refl (Xt.take a ++ [c])) hsub
      omega
    · have hsub : (Yt.take b ++ [c]).Sublist (Yt.take (b + 1) ++ [c]) :=
        (List.take_sublist_take_left (Nat.le_succ b)).append (List.Sublist.refl [c])
      have hm := lcsLen_mono (List.Sublist.refl (Xt.take a)) hsub
      omega
  | @diag a b a' b' c rest ha hb hchX hchY hLx hLy _ _ _ =>
    refine ⟨c, ?_, ?_⟩
    · unfold dpL at hLx ⊢
      rw [← hchX, ← take_succ_eq_append ha]
      omega
    · unfold dpL at hLy ⊢
      rw [← hchY, ← take_succ_eq_append hb]
      omega

/-- The core covering invariant of `S**^{red}(4,3)` at position `(a, b)` on `(Xt, Yt)`. -/
structure Inv (Xt Yt : List (Fin 4)) (a b : Nat) (s : RawSt) : Prop where
  valid : s.valid
  ha4 : 4 ≤ a
  haLen : a ≤ Xt.length
  hb4 : 4 ≤ b
  hbLen : b ≤ Yt.length
  -- Shifted column boundary lower bounds (D_col[4] = 4)
  col3 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dxm 3)) ≤ dpL Xt Yt (a - 1) b + 4
  col2 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dxm 3) - b2n (getBit4 s.dxm 2)) ≤ dpL Xt Yt (a - 2) b + 4
  col1 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dxm 3) - b2n (getBit4 s.dxm 2) - b2n (getBit4 s.dxm 1)) ≤ dpL Xt Yt (a - 3) b + 4
  col0 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dxm 3) - b2n (getBit4 s.dxm 2) - b2n (getBit4 s.dxm 1) - b2n (getBit4 s.dxm 0)) ≤ dpL Xt Yt (a - 4) b + 4
  -- Shifted row boundary lower bounds (D_row[3] = 4)
  row2 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dym 2)) ≤ dpL Xt Yt a (b - 1) + 4
  row1 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dym 2) - b2n (getBit4 s.dym 1)) ≤ dpL Xt Yt a (b - 2) + 4
  row0 : dpL Xt Yt a b + (4 - b2n (getBit4 s.dym 2) - b2n (getBit4 s.dym 1) - b2n (getBit4 s.dym 0)) ≤ dpL Xt Yt a (b - 3) + 4
  -- Window letters outside leading 1s
  hx0 : s.x0 = (Xt[a - 4]'(by omega)).val ∨ (s.x0 = 4 ∧ getBit4 s.dxm 0 = true)
  hx1 : s.x1 = (Xt[a - 3]'(by omega)).val ∨ (s.x1 = 4 ∧ getBit4 s.dxm 0 = true ∧ getBit4 s.dxm 1 = true)
  hx2 : s.x2 = (Xt[a - 2]'(by omega)).val ∨ (s.x2 = 4 ∧ getBit4 s.dxm 0 = true ∧ getBit4 s.dxm 1 = true ∧ getBit4 s.dxm 2 = true)
  hx3 : s.x3 = (Xt[a - 1]'(by omega)).val ∨ (s.x3 = 4 ∧ getBit4 s.dxm 0 = true ∧ getBit4 s.dxm 1 = true ∧ getBit4 s.dxm 2 = true ∧ getBit4 s.dxm 3 = true)
  hy0 : s.y0 = (Yt[b - 3]'(by omega)).val ∨ (s.y0 = 4 ∧ getBit4 s.dym 0 = true)
  hy1 : s.y1 = (Yt[b - 2]'(by omega)).val ∨ (s.y1 = 4 ∧ getBit4 s.dym 0 = true ∧ getBit4 s.dym 1 = true)
  hy2 : s.y2 = (Yt[b - 1]'(by omega)).val ∨ (s.y2 = 4 ∧ getBit4 s.dym 0 = true ∧ getBit4 s.dym 1 = true ∧ getBit4 s.dym 2 = true)
  -- Forbidden mask invariants
  hV : ∀ d : Fin 4, getBit4 s.vm d.val = true → dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b)
  hUphase : s.um ≠ 0 → dpL Xt Yt (a - 1) b = dpL Xt Yt a b
  hU : ∀ d : Fin 4, getBit4 s.um d.val = true →
    dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) ∨
    dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a) (Yt.take b ++ [d])

/-- Helper: one single-row DP extension step (handles both live char and dead leading-1 char!). -/
private lemma rowExt_step {Xt Yt : List (Fin 4)} {a b k : Nat} {d : Fin 4}
    {y : Nat} {dprev dcur rprev : Nat}
    (hk : k < b) (hbLen : b ≤ Yt.length)
    (hdp : dpL Xt Yt a b + dprev ≤ dpL Xt Yt a k + 4)
    (hdc : dpL Xt Yt a b + dcur ≤ dpL Xt Yt a (k + 1) + 4)
    (hrp : dpL Xt Yt a b + rprev ≤ lcsLen (Xt.take a ++ [d]) (Yt.take k) + 4)
    (hy : y = (Yt[k]'(by omega)).val ∨ y = 4) :
    dpL Xt Yt a b + (if y == d.val then dprev + 1 else max dcur rprev) ≤
      lcsLen (Xt.take a ++ [d]) (Yt.take (k + 1)) + 4 := by
  have hkLen : k < Yt.length := by omega
  have htake : Yt.take (k + 1) = Yt.take k ++ [Yt[k]] := take_succ_eq_append hkLen
  have hmono1 : dpL Xt Yt a (k + 1) ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (k + 1)) :=
    lcsLen_mono (List.sublist_append_left _ _) (List.Sublist.refl _)
  have hmono2 : lcsLen (Xt.take a ++ [d]) (Yt.take k) ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (k + 1)) :=
    lcsLen_mono (List.Sublist.refl _) (List.take_sublist_take_left (Nat.le_succ k))
  rcases hy with hlive | hdead
  · by_cases hmatch : (y == d.val) = true
    · simp only [hmatch, ↓reduceIte]
      have heq : Yt[k] = d := by
        ext
        have hbeq : y = d.val := beq_iff_eq.mp hmatch
        omega
      rw [htake, heq, lcsLen_concat_same]
      unfold dpL at hdp ⊢
      omega
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
      unfold dpL at hdc hmono1 hrp ⊢; omega
  · have hne : (y == d.val) = false := by
      have hdlt := d.isLt
      rw [hdead]
      exact beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    unfold dpL at hdc hmono1 hrp ⊢; omega

/-- Helper: one single-column DP extension step (symmetric to `rowExt_step`). -/
private lemma colExt_step {Xt Yt : List (Fin 4)} {a b k : Nat} {d : Fin 4}
    {x : Nat} {dprev dcur cprev : Nat}
    (hk : k < a) (haLen : a ≤ Xt.length)
    (hdp : dpL Xt Yt a b + dprev ≤ dpL Xt Yt k b + 4)
    (hdc : dpL Xt Yt a b + dcur ≤ dpL Xt Yt (k + 1) b + 4)
    (hcp : dpL Xt Yt a b + cprev ≤ lcsLen (Xt.take k) (Yt.take b ++ [d]) + 4)
    (hx : x = (Xt[k]'(by omega)).val ∨ x = 4) :
    dpL Xt Yt a b + (if x == d.val then dprev + 1 else max dcur cprev) ≤
      lcsLen (Xt.take (k + 1)) (Yt.take b ++ [d]) + 4 := by
  have hkLen : k < Xt.length := by omega
  have htake : Xt.take (k + 1) = Xt.take k ++ [Xt[k]] := take_succ_eq_append hkLen
  have hmono1 : dpL Xt Yt (k + 1) b ≤ lcsLen (Xt.take (k + 1)) (Yt.take b ++ [d]) :=
    lcsLen_mono (List.Sublist.refl _) (List.sublist_append_left _ _)
  have hmono2 : lcsLen (Xt.take k) (Yt.take b ++ [d]) ≤ lcsLen (Xt.take (k + 1)) (Yt.take b ++ [d]) :=
    lcsLen_mono (List.take_sublist_take_left (Nat.le_succ k)) (List.Sublist.refl _)
  rcases hx with hlive | hdead
  · by_cases hmatch : (x == d.val) = true
    · simp only [hmatch, ↓reduceIte]
      have heq : Xt[k] = d := by
        ext
        have hbeq : x = d.val := beq_iff_eq.mp hmatch
        omega
      rw [htake, heq, lcsLen_concat_same]
      unfold dpL at hdp ⊢
      omega
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
      unfold dpL at hdc hmono1 hcp ⊢; omega
  · have hne : (x == d.val) = false := by
      have hdlt := d.isLt
      rw [hdead]
      exact beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    unfold dpL at hdc hmono1 hcp ⊢; omega

/-- Helper: one DP step preserves `0/1` monotonicity and stays within `d_i .. d_i + 1`. -/
private lemma dp_step_bound {dprev dcur rprev : Nat} {m : Bool}
    (hd : dprev ≤ dcur ∧ dcur ≤ dprev + 1) (hr : dprev ≤ rprev ∧ rprev ≤ dprev + 1) :
    let r := if m then dprev + 1 else max dcur rprev
    dcur ≤ r ∧ r ≤ dcur + 1 ∧ rprev ≤ r ∧ r ≤ rprev + 1 := by
  cases m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Basic arithmetic properties of `rowExt` (0/1 consecutive differences and endpoint ≥ 4). -/
lemma rowExt_diffs (y0 y1 y2 : Nat) (dy0 dy1 dy2 : Bool) (d : Nat) :
    let r := rowExt y0 y1 y2 dy0 dy1 dy2 d
    r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.1 + 1 ∧
    r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.1 + 1 ∧
    r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 ≤ r.2.2.1 + 1 ∧
    4 ≤ r.2.2.2 := by
  unfold rowExt
  dsimp only
  have hd2 : 4 - b2n dy2 ≤ 4 ∧ 4 ≤ (4 - b2n dy2) + 1 := by unfold b2n; cases dy2 <;> simp
  have hd1 : 4 - b2n dy2 - b2n dy1 ≤ 4 - b2n dy2 ∧ 4 - b2n dy2 ≤ (4 - b2n dy2 - b2n dy1) + 1 := by
    unfold b2n; cases dy2 <;> cases dy1 <;> simp
  have hd0 : 4 - b2n dy2 - b2n dy1 - b2n dy0 ≤ 4 - b2n dy2 - b2n dy1 ∧
      4 - b2n dy2 - b2n dy1 ≤ (4 - b2n dy2 - b2n dy1 - b2n dy0) + 1 := by
    unfold b2n; cases dy2 <;> cases dy1 <;> cases dy0 <;> simp
  have h1 := dp_step_bound (m := (y0 == d)) hd0 ⟨Nat.le_refl _, Nat.le_succ _⟩
  have h2 := dp_step_bound (m := (y1 == d)) hd1 ⟨h1.1, h1.2.1⟩
  have h3 := dp_step_bound (m := (y2 == d)) hd2 ⟨h2.1, h2.2.1⟩
  exact ⟨h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, h3.2.2.1, h3.2.2.2, h3.1⟩

/-- Basic arithmetic properties of `colExt` (0/1 consecutive differences and endpoint ≥ 4). -/
lemma colExt_diffs (x0 x1 x2 x3 : Nat) (dx0 dx1 dx2 dx3 : Bool) (d : Nat) :
    let c := colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 d
    c.1 ≤ c.2.1 ∧ c.2.1 ≤ c.1 + 1 ∧
    c.2.1 ≤ c.2.2.1 ∧ c.2.2.1 ≤ c.2.1 + 1 ∧
    c.2.2.1 ≤ c.2.2.2.1 ∧ c.2.2.2.1 ≤ c.2.2.1 + 1 ∧
    c.2.2.2.1 ≤ c.2.2.2.2 ∧ c.2.2.2.2 ≤ c.2.2.2.1 + 1 ∧
    4 ≤ c.2.2.2.2 := by
  unfold colExt
  dsimp only
  have hd3 : 4 - b2n dx3 ≤ 4 ∧ 4 ≤ (4 - b2n dx3) + 1 := by unfold b2n; cases dx3 <;> simp
  have hd2 : 4 - b2n dx3 - b2n dx2 ≤ 4 - b2n dx3 ∧ 4 - b2n dx3 ≤ (4 - b2n dx3 - b2n dx2) + 1 := by
    unfold b2n; cases dx3 <;> cases dx2 <;> simp
  have hd1 : 4 - b2n dx3 - b2n dx2 - b2n dx1 ≤ 4 - b2n dx3 - b2n dx2 ∧
      4 - b2n dx3 - b2n dx2 ≤ (4 - b2n dx3 - b2n dx2 - b2n dx1) + 1 := by
    unfold b2n; cases dx3 <;> cases dx2 <;> cases dx1 <;> simp
  have hd0 : 4 - b2n dx3 - b2n dx2 - b2n dx1 - b2n dx0 ≤ 4 - b2n dx3 - b2n dx2 - b2n dx1 ∧
      4 - b2n dx3 - b2n dx2 - b2n dx1 ≤ (4 - b2n dx3 - b2n dx2 - b2n dx1 - b2n dx0) + 1 := by
    unfold b2n; cases dx3 <;> cases dx2 <;> cases dx1 <;> cases dx0 <;> simp
  have h1 := dp_step_bound (m := (x0 == d)) hd0 ⟨Nat.le_refl _, Nat.le_succ _⟩
  have h2 := dp_step_bound (m := (x1 == d)) hd1 ⟨h1.1, h1.2.1⟩
  have h3 := dp_step_bound (m := (x2 == d)) hd2 ⟨h2.1, h2.2.1⟩
  have h4 := dp_step_bound (m := (x3 == d)) hd3 ⟨h3.1, h3.2.1⟩
  exact ⟨h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, h3.2.2.1, h3.2.2.2, h4.2.2.1, h4.2.2.2, h4.1⟩

lemma rowExt_le_four_of_dy2_true (y0 y1 y2 : Nat) (dy0 dy1 : Bool) (d : Nat) :
    (rowExt y0 y1 y2 dy0 dy1 true d).2.2.2 ≤ 4 := by
  unfold rowExt
  dsimp only
  have hd2 : 4 - b2n true = 3 := rfl
  have hd1 : 4 - b2n true - b2n dy1 ≤ 3 := by unfold b2n; cases dy1 <;> simp
  have hd0 : 4 - b2n true - b2n dy1 - b2n dy0 ≤ 4 - b2n true - b2n dy1 := by unfold b2n; cases dy1 <;> cases dy0 <;> simp
  have h1 : (if (y0 == d) = true then 4 - b2n true - b2n dy1 - b2n dy0 + 1 else max (4 - b2n true - b2n dy1) (4 - b2n true - b2n dy1 - b2n dy0)) ≤ 4 - b2n true - b2n dy1 + 1 := by
    split_ifs <;> omega
  have h2 : (if (y1 == d) = true then 4 - b2n true - b2n dy1 + 1 else max (4 - b2n true) (if (y0 == d) = true then 4 - b2n true - b2n dy1 - b2n dy0 + 1 else max (4 - b2n true - b2n dy1) (4 - b2n true - b2n dy1 - b2n dy0))) ≤ 4 := by
    split_ifs <;> omega
  split_ifs <;> omega

lemma colExt_le_four_of_dx3_true (x0 x1 x2 x3 : Nat) (dx0 dx1 dx2 : Bool) (d : Nat) :
    (colExt x0 x1 x2 x3 dx0 dx1 dx2 true d).2.2.2.2 ≤ 4 := by
  unfold colExt
  dsimp only
  have hd3 : 4 - b2n true = 3 := rfl
  have hd2 : 4 - b2n true - b2n dx2 ≤ 3 := by unfold b2n; cases dx2 <;> simp
  have hd1 : 4 - b2n true - b2n dx2 - b2n dx1 ≤ 4 - b2n true - b2n dx2 := by unfold b2n; cases dx2 <;> cases dx1 <;> simp
  have hd0 : 4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0 ≤ 4 - b2n true - b2n dx2 - b2n dx1 := by unfold b2n; cases dx2 <;> cases dx1 <;> cases dx0 <;> simp
  have h1 : (if (x0 == d) = true then 4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0 + 1 else max (4 - b2n true - b2n dx2 - b2n dx1) (4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0)) ≤ 4 - b2n true - b2n dx2 - b2n dx1 + 1 := by
    split_ifs <;> omega
  have h2 : (if (x1 == d) = true then 4 - b2n true - b2n dx2 - b2n dx1 + 1 else max (4 - b2n true - b2n dx2) (if (x0 == d) = true then 4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0 + 1 else max (4 - b2n true - b2n dx2 - b2n dx1) (4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0))) ≤ 4 - b2n true - b2n dx2 + 1 := by
    split_ifs <;> omega
  have h3 : (if (x2 == d) = true then 4 - b2n true - b2n dx2 + 1 else max (4 - b2n true) (if (x1 == d) = true then 4 - b2n true - b2n dx2 - b2n dx1 + 1 else max (4 - b2n true - b2n dx2) (if (x0 == d) = true then 4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0 + 1 else max (4 - b2n true - b2n dx2 - b2n dx1) (4 - b2n true - b2n dx2 - b2n dx1 - b2n dx0)))) ≤ 4 := by
    split_ifs <;> omega
  split_ifs <;> omega

/-- Soundness of all 4 entries of `rowExt` under `Inv`. -/
lemma rowExt_bounds {Xt Yt : List (Fin 4)} {a b : Nat} {s : RawSt}
    (hI : Inv Xt Yt a b s) (d : Fin 4) :
    let r := rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val
    dpL Xt Yt a b + r.1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 3)) + 4 ∧
    dpL Xt Yt a b + r.2.1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 2)) + 4 ∧
    dpL Xt Yt a b + r.2.2.1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 1)) + 4 ∧
    dpL Xt Yt a b + r.2.2.2 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) + 4 := by
  have hb4 := hI.hb4; have hbLen := hI.hbLen
  let dy0 := getBit4 s.dym 0
  let dy1 := getBit4 s.dym 1
  let dy2 := getBit4 s.dym 2
  let d3 := 4
  let d2 := d3 - b2n dy2
  let d1 := d2 - b2n dy1
  let d0 := d1 - b2n dy0
  have hmono0 : dpL Xt Yt a (b - 3) ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 3)) :=
    lcsLen_mono (List.sublist_append_left _ _) (List.Sublist.refl _)
  have hr0 : dpL Xt Yt a b + d0 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 3)) + 4 := by
    dsimp only [d0, d1, d2, d3, dy0, dy1, dy2]; have := hI.row0; omega
  have hr1 : dpL Xt Yt a b + (if s.y0 == d.val then d0 + 1 else max d1 d0) ≤
      lcsLen (Xt.take a ++ [d]) (Yt.take (b - 2)) + 4 := by
    have hbe : (b - 3) + 1 = b - 2 := by omega
    rw [← hbe]
    exact rowExt_step (k := b - 3) (by omega) hbLen hI.row0 (by rw [hbe]; exact hI.row1) hr0
      (hI.hy0.imp id fun h => h.1)
  let r1 := if s.y0 == d.val then d0 + 1 else max d1 d0
  have hr2 : dpL Xt Yt a b + (if s.y1 == d.val then d1 + 1 else max d2 r1) ≤
      lcsLen (Xt.take a ++ [d]) (Yt.take (b - 1)) + 4 := by
    have hbe : (b - 2) + 1 = b - 1 := by omega
    rw [← hbe]
    exact rowExt_step (k := b - 2) (by omega) hbLen hI.row1 (by rw [hbe]; exact hI.row2) hr1
      (hI.hy1.imp id fun h => h.1)
  let r2 := if s.y1 == d.val then d1 + 1 else max d2 r1
  have hr3 : dpL Xt Yt a b + (if s.y2 == d.val then d2 + 1 else max d3 r2) ≤
      lcsLen (Xt.take a ++ [d]) (Yt.take b) + 4 := by
    have hbe : (b - 1) + 1 = b := by omega
    conv_rhs => rw [← hbe]
    exact rowExt_step (k := b - 1) (by omega) hbLen hI.row2 (by rw [hbe]) hr2
      (hI.hy2.imp id fun h => h.1)
  exact ⟨hr0, hr1, hr2, hr3⟩

/-- Soundness of all 5 entries of `colExt` under `Inv`. -/
lemma colExt_bounds {Xt Yt : List (Fin 4)} {a b : Nat} {s : RawSt}
    (hI : Inv Xt Yt a b s) (d : Fin 4) :
    let c := colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val
    dpL Xt Yt a b + c.1 ≤ lcsLen (Xt.take (a - 4)) (Yt.take b ++ [d]) + 4 ∧
    dpL Xt Yt a b + c.2.1 ≤ lcsLen (Xt.take (a - 3)) (Yt.take b ++ [d]) + 4 ∧
    dpL Xt Yt a b + c.2.2.1 ≤ lcsLen (Xt.take (a - 2)) (Yt.take b ++ [d]) + 4 ∧
    dpL Xt Yt a b + c.2.2.2.1 ≤ lcsLen (Xt.take (a - 1)) (Yt.take b ++ [d]) + 4 ∧
    dpL Xt Yt a b + c.2.2.2.2 ≤ lcsLen (Xt.take a) (Yt.take b ++ [d]) + 4 := by
  have ha4 := hI.ha4; have haLen := hI.haLen
  let dx0 := getBit4 s.dxm 0
  let dx1 := getBit4 s.dxm 1
  let dx2 := getBit4 s.dxm 2
  let dx3 := getBit4 s.dxm 3
  let d4 := 4
  let d3 := d4 - b2n dx3
  let d2 := d3 - b2n dx2
  let d1 := d2 - b2n dx1
  let d0 := d1 - b2n dx0
  have hmono0 : dpL Xt Yt (a - 4) b ≤ lcsLen (Xt.take (a - 4)) (Yt.take b ++ [d]) :=
    lcsLen_mono (List.Sublist.refl _) (List.sublist_append_left _ _)
  have hc0 : dpL Xt Yt a b + d0 ≤ lcsLen (Xt.take (a - 4)) (Yt.take b ++ [d]) + 4 := by
    dsimp only [d0, d1, d2, d3, d4, dx0, dx1, dx2, dx3]; have := hI.col0; omega
  have hc1 : dpL Xt Yt a b + (if s.x0 == d.val then d0 + 1 else max d1 d0) ≤
      lcsLen (Xt.take (a - 3)) (Yt.take b ++ [d]) + 4 := by
    have hae : (a - 4) + 1 = a - 3 := by omega
    rw [← hae]
    exact colExt_step (k := a - 4) (by omega) haLen hI.col0 (by rw [hae]; exact hI.col1) hc0
      (hI.hx0.imp id fun h => h.1)
  let c1 := if s.x0 == d.val then d0 + 1 else max d1 d0
  have hc2 : dpL Xt Yt a b + (if s.x1 == d.val then d1 + 1 else max d2 c1) ≤
      lcsLen (Xt.take (a - 2)) (Yt.take b ++ [d]) + 4 := by
    have hae : (a - 3) + 1 = a - 2 := by omega
    rw [← hae]
    exact colExt_step (k := a - 3) (by omega) haLen hI.col1 (by rw [hae]; exact hI.col2) hc1
      (hI.hx1.imp id fun h => h.1)
  let c2 := if s.x1 == d.val then d1 + 1 else max d2 c1
  have hc3 : dpL Xt Yt a b + (if s.x2 == d.val then d2 + 1 else max d3 c2) ≤
      lcsLen (Xt.take (a - 1)) (Yt.take b ++ [d]) + 4 := by
    have hae : (a - 2) + 1 = a - 1 := by omega
    rw [← hae]
    exact colExt_step (k := a - 2) (by omega) haLen hI.col2 (by rw [hae]; exact hI.col3) hc2
      (hI.hx2.imp id fun h => h.1)
  let c3 := if s.x2 == d.val then d2 + 1 else max d3 c2
  have hc4 : dpL Xt Yt a b + (if s.x3 == d.val then d3 + 1 else max d4 c3) ≤
      lcsLen (Xt.take a) (Yt.take b ++ [d]) + 4 := by
    have hae : (a - 1) + 1 = a := by omega
    conv_rhs => rw [← hae]
    exact colExt_step (k := a - 1) (by omega) haLen hI.col3 (by rw [hae]) hc3
      (hI.hx3.imp id fun h => h.1)
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- Helper lemma: `closeRawSt` preserves `Inv` whenever an unblocked pre-state satisfies `Inv`
and either has a future DIAG letter OR has `dx3 = true, dy2 = true, vm = 0, um = 0`. -/
lemma closeRawSt_inv {Xt Yt : List (Fin 4)} {a b : Nat}
    {x0 x1 x2 x3 y0 y1 y2 vm um : Nat}
    {dx0 dx1 dx2 dx3 dy0 dy1 dy2 : Bool}
    (hpre : Inv Xt Yt a b ⟨x0, x1, x2, x3, y0, y1, y2, mkMask4 dx0 dx1 dx2 dx3, mkMask3 dy0 dy1 dy2, vm, um⟩)
    (halive : HasFutureDiag Xt Yt a b ∨ (dx3 = true ∧ dy2 = true ∧ vm = 0 ∧ um = 0)) :
    ∃ s', closeRawSt x0 x1 x2 x3 y0 y1 y2 dx0 dx1 dx2 dx3 dy0 dy1 dy2 vm um = some s' ∧
      Inv Xt Yt a b s' := by
  have hdx_bits :
      getBit4 (mkMask4 dx0 dx1 dx2 dx3) 0 = dx0 ∧
      getBit4 (mkMask4 dx0 dx1 dx2 dx3) 1 = dx1 ∧
      getBit4 (mkMask4 dx0 dx1 dx2 dx3) 2 = dx2 ∧
      getBit4 (mkMask4 dx0 dx1 dx2 dx3) 3 = dx3 :=
    ⟨getBit4_mkMask4 _ _ _ _ 0, getBit4_mkMask4 _ _ _ _ 1,
      getBit4_mkMask4 _ _ _ _ 2, getBit4_mkMask4 _ _ _ _ 3⟩
  have hdy_bits :
      getBit4 (mkMask3 dy0 dy1 dy2) 0 = dy0 ∧
      getBit4 (mkMask3 dy0 dy1 dy2) 1 = dy1 ∧
      getBit4 (mkMask3 dy0 dy1 dy2) 2 = dy2 := by
    cases dy0 <;> cases dy1 <;> cases dy2 <;> decide
  have hrf_sound : ∀ d : Fin 4, (rowExt y0 y1 y2 dy0 dy1 dy2 d.val).2.2.2 ≥ 5 →
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) := by
    intro d hd
    have hrb := (rowExt_bounds hpre d).2.2.2
    dsimp only at hrb
    rw [hdy_bits.1, hdy_bits.2.1, hdy_bits.2.2] at hrb
    omega
  have hcf_sound : ∀ d : Fin 4, (colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 d.val).2.2.2.2 ≥ 5 →
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a) (Yt.take b ++ [d]) := by
    intro d hd
    have hcb := (colExt_bounds hpre d).2.2.2.2
    dsimp only at hcb
    rw [hdx_bits.1, hdx_bits.2.1, hdx_bits.2.2.1, hdx_bits.2.2.2] at hcb
    omega
  let rf : Fin 4 → Bool := fun d => decide ((rowExt y0 y1 y2 dy0 dy1 dy2 d.val).2.2.2 ≥ 5)
  let cf : Fin 4 → Bool := fun d => decide ((colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 d.val).2.2.2.2 ≥ 5)
  let nv : Fin 4 → Bool := fun d => getBit4 vm d.val || rf d
  let uNon : Bool := um != 0
  let nu : Fin 4 → Bool := fun d => uNon && (getBit4 um d.val || cf d || nv d)
  have hnv_one : ∀ d : Fin 4, nv d = true →
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) := by
    intro d hd
    simp only [nv, rf, Bool.or_eq_true, decide_eq_true_eq] at hd
    rcases hd with h1 | h2
    · exact hpre.hV d h1
    · exact hrf_sound d h2
  have hnu_one : ∀ d : Fin 4, nu d = true →
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) ∨
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a) (Yt.take b ++ [d]) := by
    intro d hd
    simp only [nu, cf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    rcases hd.2 with (h1 | h2) | h3
    · exact hpre.hU d h1
    · exact Or.inr (hcf_sound d h2)
    · exact Or.inl (hnv_one d h3)
  have hnv_sound : ∀ d : Fin 4, getBit4 (mkMask4 (nv 0) (nv 1) (nv 2) (nv 3)) d.val = true →
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) := by
    intro d hd
    rw [getBit4_mkMask4] at hd
    match d with
    | ⟨0, _⟩ => exact hnv_one 0 hd
    | ⟨1, _⟩ => exact hnv_one 1 hd
    | ⟨2, _⟩ => exact hnv_one 2 hd
    | ⟨3, _⟩ => exact hnv_one 3 hd
  have hnu_sound : ∀ d : Fin 4, getBit4 (mkMask4 (nu 0) (nu 1) (nu 2) (nu 3)) d.val = true →
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) ∨
      dpL Xt Yt a b + 1 ≤ lcsLen (Xt.take a) (Yt.take b ++ [d]) := by
    intro d hd
    rw [getBit4_mkMask4] at hd
    match d with
    | ⟨0, _⟩ => exact hnu_one 0 hd
    | ⟨1, _⟩ => exact hnu_one 1 hd
    | ⟨2, _⟩ => exact hnu_one 2 hd
    | ⟨3, _⟩ => exact hnu_one 3 hd
  have hnotfull : ¬ (((nv 0 || nu 0 || cf 0) && (nv 1 || nu 1 || cf 1) &&
      (nv 2 || nu 2 || cf 2) && (nv 3 || nu 3 || cf 3)) = true) := by
    intro hfull
    simp only [Bool.and_eq_true] at hfull
    rcases halive with ⟨c, hcx, hcy⟩ | ⟨hdx3, hdy2, hvm0, hum0⟩
    · have hc_true : (nv c || nu c || cf c) = true := by
        match c with
        | ⟨0, _⟩ => exact hfull.1.1.1
        | ⟨1, _⟩ => exact hfull.1.1.2
        | ⟨2, _⟩ => exact hfull.1.2
        | ⟨3, _⟩ => exact hfull.2
      simp only [Bool.or_eq_true] at hc_true
      rcases hc_true with (h1 | h2) | h3
      · have := hnv_one c h1; omega
      · rcases hnu_one c h2 with hu1 | hu2 <;> omega
      · simp only [cf, decide_eq_true_eq] at h3; have := hcf_sound c h3; omega
    · subst hdx3; subst hdy2; subst hvm0; subst hum0
      have hrf0_f : rf 0 = false := by
        simp only [rf, Fin.val_zero, decide_eq_false_iff_not, not_le]
        have := rowExt_le_four_of_dy2_true y0 y1 y2 dy0 dy1 0
        omega
      have hcf0_f : cf 0 = false := by
        simp only [cf, Fin.val_zero, decide_eq_false_iff_not, not_le]
        have := colExt_le_four_of_dx3_true x0 x1 x2 x3 dx0 dx1 dx2 0
        omega
      have h0 := hfull.1.1.1
      simp [nv, nu, uNon, hrf0_f, hcf0_f, getBit4] at h0
  have hcl_eq : closeRawSt x0 x1 x2 x3 y0 y1 y2 dx0 dx1 dx2 dx3 dy0 dy1 dy2 vm um =
      some ⟨if dx0 then 4 else x0, if dx0 && dx1 then 4 else x1,
            if dx0 && dx1 && dx2 then 4 else x2, if dx0 && dx1 && dx2 && dx3 then 4 else x3,
            if dy0 then 4 else y0, if dy0 && dy1 then 4 else y1, if dy0 && dy1 && dy2 then 4 else y2,
            mkMask4 dx0 dx1 dx2 dx3, mkMask3 dy0 dy1 dy2,
            mkMask4 (nv 0) (nv 1) (nv 2) (nv 3), mkMask4 (nu 0) (nu 1) (nu 2) (nu 3)⟩ := by
    unfold closeRawSt
    change (if ((nv 0 || nu 0 || cf 0) && (nv 1 || nu 1 || cf 1) &&
                (nv 2 || nu 2 || cf 2) && (nv 3 || nu 3 || cf 3)) = true then none else _) = _
    simp only [hnotfull, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨_, hcl_eq, ?_⟩
  refine {
    valid := closeRawSt_valid hpre.valid.1 hpre.valid.2.1 hpre.valid.2.2.1 hpre.valid.2.2.2.1
      hpre.valid.2.2.2.2.1 hpre.valid.2.2.2.2.2.1 hpre.valid.2.2.2.2.2.2.1 hcl_eq
    ha4 := hpre.ha4
    haLen := hpre.haLen
    hb4 := hpre.hb4
    hbLen := hpre.hbLen
    col3 := hpre.col3
    col2 := hpre.col2
    col1 := hpre.col1
    col0 := hpre.col0
    row2 := hpre.row2
    row1 := hpre.row1
    row0 := hpre.row0
    hx0 := by
      dsimp only
      by_cases h : dx0 = true
      · exact Or.inr ⟨by simp [h], by rw [hdx_bits.1]; exact h⟩
      · rw [ite_eq_right (fun ht => absurd ht h)]; exact hpre.hx0
    hx1 := by
      dsimp only
      by_cases h : (dx0 && dx1) = true
      · simp only [Bool.and_eq_true] at h
        exact Or.inr ⟨by simp [h.1, h.2], by rw [hdx_bits.1]; exact h.1, by rw [hdx_bits.2.1]; exact h.2⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hpre.hx1
    hx2 := by
      dsimp only
      by_cases h : (dx0 && dx1 && dx2) = true
      · simp only [Bool.and_eq_true] at h
        exact Or.inr ⟨by simp [h.1.1, h.1.2, h.2], by rw [hdx_bits.1]; exact h.1.1,
          by rw [hdx_bits.2.1]; exact h.1.2, by rw [hdx_bits.2.2.1]; exact h.2⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hpre.hx2
    hx3 := by
      dsimp only
      by_cases h : (dx0 && dx1 && dx2 && dx3) = true
      · simp only [Bool.and_eq_true] at h
        exact Or.inr ⟨by simp [h.1.1.1, h.1.1.2, h.1.2, h.2], by rw [hdx_bits.1]; exact h.1.1.1,
          by rw [hdx_bits.2.1]; exact h.1.1.2, by rw [hdx_bits.2.2.1]; exact h.1.2,
          by rw [hdx_bits.2.2.2]; exact h.2⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hpre.hx3
    hy0 := by
      dsimp only
      by_cases h : dy0 = true
      · exact Or.inr ⟨by simp [h], by rw [hdy_bits.1]; exact h⟩
      · rw [ite_eq_right (fun ht => absurd ht h)]; exact hpre.hy0
    hy1 := by
      dsimp only
      by_cases h : (dy0 && dy1) = true
      · simp only [Bool.and_eq_true] at h
        exact Or.inr ⟨by simp [h.1, h.2], by rw [hdy_bits.1]; exact h.1, by rw [hdy_bits.2.1]; exact h.2⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hpre.hy1
    hy2 := by
      dsimp only
      by_cases h : (dy0 && dy1 && dy2) = true
      · simp only [Bool.and_eq_true] at h
        exact Or.inr ⟨by simp [h.1.1, h.1.2, h.2], by rw [hdy_bits.1]; exact h.1.1,
          by rw [hdy_bits.2.1]; exact h.1.2, by rw [hdy_bits.2.2]; exact h.2⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hpre.hy2
    hV := hnv_sound
    hUphase := fun hne => by
      have hum_ne : um ≠ 0 := by
        intro hz
        have hfalse : uNon = false := by simp [uNon, hz]
        have h0 : mkMask4 (nu 0) (nu 1) (nu 2) (nu 3) = 0 := by simp [nu, hfalse, mkMask4]
        exact hne h0
      exact hpre.hUphase hum_ne
    hU := hnu_sound
  }

/-- Initial state `startSt` satisfies `Inv` at `(4, 4)` on `(0^4 ++ X, 0^4 ++ Y)`. -/
lemma startSt_inv (X Y : List (Fin 4)) :
    Inv (List.replicate 4 0 ++ X) (List.replicate 4 0 ++ Y) 4 4 startSt := by
  set Xt := List.replicate 4 (0 : Fin 4) ++ X
  set Yt := List.replicate 4 (0 : Fin 4) ++ Y
  have hL : ∀ a b, a ≤ 4 → b ≤ 4 → dpL Xt Yt a b = min a b := fun a b ha _ =>
    lcsLen_replicate_prefix_left (h := 4) ha
  refine {
    valid := startSt_valid
    ha4 := Nat.le_refl 4
    haLen := by simp [Xt]
    hb4 := Nat.le_refl 4
    hbLen := by simp [Yt]
    col3 := by rw [hL 4 4 (by omega) (by omega), hL 3 4 (by omega) (by omega)]; decide
    col2 := by rw [hL 4 4 (by omega) (by omega), hL 2 4 (by omega) (by omega)]; decide
    col1 := by rw [hL 4 4 (by omega) (by omega), hL 1 4 (by omega) (by omega)]; decide
    col0 := by rw [hL 4 4 (by omega) (by omega), hL 0 4 (by omega) (by omega)]; decide
    row2 := by rw [hL 4 4 (by omega) (by omega), hL 4 3 (by omega) (by omega)]; decide
    row1 := by rw [hL 4 4 (by omega) (by omega), hL 4 2 (by omega) (by omega)]; decide
    row0 := by rw [hL 4 4 (by omega) (by omega), hL 4 1 (by omega) (by omega)]; decide
    hx0 := Or.inr ⟨rfl, by decide⟩
    hx1 := Or.inr ⟨rfl, by decide, by decide⟩
    hx2 := Or.inr ⟨rfl, by decide, by decide, by decide⟩
    hx3 := Or.inr ⟨rfl, by decide, by decide, by decide, by decide⟩
    hy0 := Or.inr ⟨rfl, by decide⟩
    hy1 := Or.inr ⟨rfl, by decide, by decide⟩
    hy2 := Or.inr ⟨rfl, by decide, by decide, by decide⟩
    hV := fun d hd => by match d with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [startSt, getBit4] at hd
    hUphase := fun h => absurd rfl h
    hU := fun d hd => by match d with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [startSt, getBit4] at hd
  }

/-- Helper: reconstruct shifted differences `(a0, a1, a2, a3)` from `(b2n (a1-a0==1), ...)`. -/
private lemma diff3_eq {r0 r1 r2 r3 : Nat}
    (h01 : r0 ≤ r1 ∧ r1 ≤ r0 + 1) (h12 : r1 ≤ r2 ∧ r2 ≤ r1 + 1)
    (h23 : r2 ≤ r3 ∧ r3 ≤ r2 + 1) (hr3 : r3 = 4) :
    4 - b2n (r3 - r2 == 1) = r2 ∧
    4 - b2n (r3 - r2 == 1) - b2n (r2 - r1 == 1) = r1 ∧
    4 - b2n (r3 - r2 == 1) - b2n (r2 - r1 == 1) - b2n (r1 - r0 == 1) = r0 := by
  unfold b2n
  have e1 : (r3 - r2 == 1) = decide (r3 - r2 = 1) := rfl
  have e2 : (r2 - r1 == 1) = decide (r2 - r1 = 1) := rfl
  have e3 : (r1 - r0 == 1) = decide (r1 - r0 = 1) := rfl
  rw [e1, e2, e3]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

private lemma diff4_eq {c0 c1 c2 c3 c4 : Nat}
    (h01 : c0 ≤ c1 ∧ c1 ≤ c0 + 1) (h12 : c1 ≤ c2 ∧ c2 ≤ c1 + 1)
    (h23 : c2 ≤ c3 ∧ c3 ≤ c2 + 1) (h34 : c3 ≤ c4 ∧ c4 ≤ c3 + 1) (hc4 : c4 = 4) :
    4 - b2n (c4 - c3 == 1) = c3 ∧
    4 - b2n (c4 - c3 == 1) - b2n (c3 - c2 == 1) = c2 ∧
    4 - b2n (c4 - c3 == 1) - b2n (c3 - c2 == 1) - b2n (c2 - c1 == 1) = c1 ∧
    4 - b2n (c4 - c3 == 1) - b2n (c3 - c2 == 1) - b2n (c2 - c1 == 1) - b2n (c1 - c0 == 1) = c0 := by
  unfold b2n
  have e1 : (c4 - c3 == 1) = decide (c4 - c3 = 1) := rfl
  have e2 : (c3 - c2 == 1) = decide (c3 - c2 = 1) := rfl
  have e3 : (c2 - c1 == 1) = decide (c2 - c1 = 1) := rfl
  have e4 : (c1 - c0 == 1) = decide (c1 - c0 = 1) := rfl
  rw [e1, e2, e3, e4]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- Leading-1 persistence for `rowExt`: if `dy0 = true`, then `r1 - r0 = 1`, etc. -/
private lemma rowExt_lead1 (y0 y1 y2 : Nat) (dy0 dy1 dy2 : Bool) (d : Nat) :
    let r := rowExt y0 y1 y2 dy0 dy1 dy2 d
    (dy0 = true → (r.2.1 - r.1 == 1) = true) ∧
    (dy0 = true → dy1 = true → (r.2.2.1 - r.2.1 == 1) = true) ∧
    (dy0 = true → dy1 = true → dy2 = true → (r.2.2.2 - r.2.2.1 == 1) = true) := by
  unfold rowExt b2n
  refine ⟨?_, ?_, ?_⟩
  · intro h0; subst h0; cases dy1 <;> cases dy2 <;> dsimp only <;>
      (by_cases m0 : (y0 == d) = true <;> simp only [m0, Bool.false_eq_true, ↓reduceIte] <;> decide)
  · intro h0 h1; subst h0; subst h1; cases dy2 <;> dsimp only <;>
      (by_cases m0 : (y0 == d) = true <;> by_cases m1 : (y1 == d) = true <;>
        simp only [m0, m1, Bool.false_eq_true, ↓reduceIte] <;> decide)
  · intro h0 h1 h2; subst h0; subst h1; subst h2; dsimp only
    by_cases m0 : (y0 == d) = true <;> by_cases m1 : (y1 == d) = true <;> by_cases m2 : (y2 == d) = true <;>
      simp only [m0, m1, m2, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- Leading-1 persistence for `colExt`: if `dx0 = true`, then `c1 - c0 = 1`, etc. -/
private lemma colExt_lead1 (x0 x1 x2 x3 : Nat) (dx0 dx1 dx2 dx3 : Bool) (d : Nat) :
    let c := colExt x0 x1 x2 x3 dx0 dx1 dx2 dx3 d
    (dx0 = true → (c.2.1 - c.1 == 1) = true) ∧
    (dx0 = true → dx1 = true → (c.2.2.1 - c.2.1 == 1) = true) ∧
    (dx0 = true → dx1 = true → dx2 = true → (c.2.2.2.1 - c.2.2.1 == 1) = true) ∧
    (dx0 = true → dx1 = true → dx2 = true → dx3 = true → (c.2.2.2.2 - c.2.2.2.1 == 1) = true) := by
  unfold colExt b2n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; subst h0; cases dx1 <;> cases dx2 <;> cases dx3 <;> dsimp only <;>
      (by_cases m0 : (x0 == d) = true <;> simp only [m0, Bool.false_eq_true, ↓reduceIte] <;> decide)
  · intro h0 h1; subst h0; subst h1; cases dx2 <;> cases dx3 <;> dsimp only <;>
      (by_cases m0 : (x0 == d) = true <;> by_cases m1 : (x1 == d) = true <;>
        simp only [m0, m1, Bool.false_eq_true, ↓reduceIte] <;> decide)
  · intro h0 h1 h2; subst h0; subst h1; subst h2; cases dx3 <;> dsimp only <;>
      (by_cases m0 : (x0 == d) = true <;> by_cases m1 : (x1 == d) = true <;> by_cases m2 : (x2 == d) = true <;>
        simp only [m0, m1, m2, Bool.false_eq_true, ↓reduceIte] <;> decide)
  · intro h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; dsimp only
    by_cases m0 : (x0 == d) = true <;> by_cases m1 : (x1 == d) = true <;>
      by_cases m2 : (x2 == d) = true <;> by_cases m3 : (x3 == d) = true <;>
      simp only [m0, m1, m2, m3, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- Covering step for DOWN(`d`). -/
lemma stepRawSt_down_inv {Xt Yt : List (Fin 4)} {a b : Nat} {s : RawSt} {d : Fin 4}
    (hI : Inv Xt Yt a b s) (ha : a < Xt.length) (hch : Xt[a] = d)
    (hL : dpL Xt Yt (a + 1) b = dpL Xt Yt a b)
    (hfut : HasFutureDiag Xt Yt (a + 1) b) :
    ∃ s', stepRawSt s (.down d) = some s' ∧ Inv Xt Yt (a + 1) b s' := by
  have ha4 := hI.ha4; have hb4 := hI.hb4; have hbLen := hI.hbLen
  have htake : Xt.take (a + 1) = Xt.take a ++ [d] := by rw [take_succ_eq_append ha, hch]
  have hrb := rowExt_bounds hI d
  have hrd := rowExt_diffs s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val
  let rw := rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val
  have hL_app : lcsLen (Xt.take a ++ [d]) (Yt.take b) = dpL Xt Yt a b := by
    rw [← htake]; exact hL
  have hrw3 : rw.2.2.2 = 4 := by
    have h1 := hrb.2.2.2
    have h2 := hrd.2.2.2.2.2.2
    change dpL Xt Yt a b + rw.2.2.2 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take b) + 4 at h1
    change 4 ≤ rw.2.2.2 at h2
    omega
  have hv_false : getBit4 s.vm d.val = false := by
    by_contra hne
    have ht : getBit4 s.vm d.val = true := by cases h : getBit4 s.vm d.val <;> simp_all
    have h1 := hI.hV d ht
    omega
  have hguard : (getBit4 s.vm d.val || decide (rw.2.2.2 ≥ 5) || (rw.2.2.2 != 4)) = false := by
    simp [hv_false, hrw3]
  let veF : Fin 4 → Bool := fun c =>
    getBit4 s.vm c.val || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c.val).2.2.2 ≥ 5)
  let uF : Fin 4 → Bool := fun c =>
    getBit4 s.um c.val || decide ((colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) c.val).2.2.2.2 ≥ 5) || (d.val == c.val)
  have hstep_eq : stepRawSt s (.down d) =
      closeRawSt s.x1 s.x2 s.x3 d.val s.y0 s.y1 s.y2
        (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) false
        (rw.2.1 - rw.1 == 1) (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1)
        (mkMask4 (veF 0) (veF 1) (veF 2) (veF 3))
        (mkMask4 (uF 0) (uF 1) (uF 2) (uF 3)) := by
    unfold stepRawSt; dsimp only; change (if (getBit4 s.vm d.val || decide (rw.2.2.2 ≥ 5) || (rw.2.2.2 != 4)) = true then none else _) = _
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep_eq]
  have hdiff := diff3_eq ⟨hrd.1, hrd.2.1⟩ ⟨hrd.2.2.1, hrd.2.2.2.1⟩ ⟨hrd.2.2.2.2.1, hrd.2.2.2.2.2.1⟩ hrw3
  have hdy_bits :
      getBit4 (mkMask3 (rw.2.1 - rw.1 == 1) (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1)) 0 = (rw.2.1 - rw.1 == 1) ∧
      getBit4 (mkMask3 (rw.2.1 - rw.1 == 1) (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1)) 1 = (rw.2.2.1 - rw.2.1 == 1) ∧
      getBit4 (mkMask3 (rw.2.1 - rw.1 == 1) (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1)) 2 = (rw.2.2.2 - rw.2.2.1 == 1) := by
    cases (rw.2.1 - rw.1 == 1) <;> cases (rw.2.2.1 - rw.2.1 == 1) <;> cases (rw.2.2.2 - rw.2.2.1 == 1) <;> decide
  have hdx_bits :
      getBit4 (mkMask4 (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) false) 0 = getBit4 s.dxm 1 ∧
      getBit4 (mkMask4 (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) false) 1 = getBit4 s.dxm 2 ∧
      getBit4 (mkMask4 (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) false) 2 = getBit4 s.dxm 3 ∧
      getBit4 (mkMask4 (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) false) 3 = false :=
    ⟨getBit4_mkMask4 _ _ _ _ 0, getBit4_mkMask4 _ _ _ _ 1, getBit4_mkMask4 _ _ _ _ 2, getBit4_mkMask4 _ _ _ _ 3⟩
  have hly := rowExt_lead1 s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) d.val
  have hly0 := hly.1
  have hly1 := hly.2.1
  have hly2 := hly.2.2
  have hV_one : ∀ c : Fin 4, veF c = true →
      dpL Xt Yt (a + 1) b + 1 ≤ lcsLen (Xt.take (a + 1) ++ [c]) (Yt.take b) := by
    intro c hc
    have hsub : (Xt.take a ++ [c]).Sublist (Xt.take (a + 1) ++ [c]) :=
      (List.take_sublist_take_left (Nat.le_succ a)).append (List.Sublist.refl [c])
    have hmono := lcsLen_mono hsub (List.Sublist.refl (Yt.take b))
    simp only [veF, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with h1 | h2
    · have := hI.hV c h1; omega
    · have := (rowExt_bounds hI c).2.2.2; omega
  have hU_one : ∀ c : Fin 4, uF c = true →
      dpL Xt Yt (a + 1) b + 1 ≤ lcsLen (Xt.take (a + 1) ++ [c]) (Yt.take b) ∨
      dpL Xt Yt (a + 1) b + 1 ≤ lcsLen (Xt.take (a + 1)) (Yt.take b ++ [c]) := by
    intro c hc
    have hmonoX : lcsLen (Xt.take a ++ [c]) (Yt.take b) ≤ lcsLen (Xt.take (a + 1) ++ [c]) (Yt.take b) :=
      lcsLen_mono ((List.take_sublist_take_left (Nat.le_succ a)).append (List.Sublist.refl [c])) (List.Sublist.refl (Yt.take b))
    have hmonoY : lcsLen (Xt.take a) (Yt.take b ++ [c]) ≤ lcsLen (Xt.take (a + 1)) (Yt.take b ++ [c]) :=
      lcsLen_mono (List.take_sublist_take_left (Nat.le_succ a)) (List.Sublist.refl (Yt.take b ++ [c]))
    simp only [uF, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h1 | h2) | h3
    · rcases hI.hU c h1 with hu1 | hu2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have := (colExt_bounds hI c).2.2.2.2; exact Or.inr (by omega)
    · right
      have hcd : c = d := Fin.ext h3.symm
      subst hcd
      rw [htake, lcsLen_concat_same]
      unfold dpL at hL ⊢; omega
  refine closeRawSt_inv ?_ (Or.inl hfut)
  refine {
    valid := ⟨hI.valid.2.1, hI.valid.2.2.1, hI.valid.2.2.2.1, Nat.le_of_lt d.isLt,
      hI.valid.2.2.2.2.1, hI.valid.2.2.2.2.2.1, hI.valid.2.2.2.2.2.2.1,
      mkMask4_lt_16 _ _ _ _, mkMask3_lt_8 _ _ _, mkMask4_lt_16 _ _ _ _, mkMask4_lt_16 _ _ _ _⟩
    ha4 := by omega
    haLen := by omega
    hb4 := hb4
    hbLen := hbLen
    col3 := by dsimp only; rw [hdx_bits.2.2.2]; change dpL Xt Yt _ _ + (4 - 0) ≤ _ + 4; simp only [Nat.sub_zero, Nat.add_sub_cancel]; omega
    col2 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1]; rw [show b2n false = 0 from rfl, Nat.sub_zero]
      have hsub : a + 1 - 2 = a - 1 := by omega
      rw [hsub]; have := hI.col3; omega
    col1 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdx_bits.2.1]; rw [show b2n false = 0 from rfl, Nat.sub_zero]
      have hsub : a + 1 - 3 = a - 2 := by omega
      rw [hsub]; have := hI.col2; omega
    col0 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdx_bits.2.1, hdx_bits.1]; rw [show b2n false = 0 from rfl, Nat.sub_zero]
      have hsub : a + 1 - 4 = a - 3 := by omega
      rw [hsub]; have := hI.col1; omega
    row2 := by
      dsimp only; rw [hdy_bits.2.2, hdiff.1]
      have h1 := hrb.2.2.1; change dpL Xt Yt a b + rw.2.2.1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 1)) + 4 at h1
      have hdp : dpL Xt Yt (a + 1) (b - 1) = lcsLen (Xt.take a ++ [d]) (Yt.take (b - 1)) := by unfold dpL; rw [htake]
      omega
    row1 := by
      dsimp only; rw [hdy_bits.2.2, hdy_bits.2.1, hdiff.2.1]
      have h1 := hrb.2.1; change dpL Xt Yt a b + rw.2.1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 2)) + 4 at h1
      have hdp : dpL Xt Yt (a + 1) (b - 2) = lcsLen (Xt.take a ++ [d]) (Yt.take (b - 2)) := by unfold dpL; rw [htake]
      omega
    row0 := by
      dsimp only; rw [hdy_bits.2.2, hdy_bits.2.1, hdy_bits.1, hdiff.2.2]
      have h1 := hrb.1; change dpL Xt Yt a b + rw.1 ≤ lcsLen (Xt.take a ++ [d]) (Yt.take (b - 3)) + 4 at h1
      have hdp : dpL Xt Yt (a + 1) (b - 3) = lcsLen (Xt.take a ++ [d]) (Yt.take (b - 3)) := by unfold dpL; rw [htake]
      omega
    hx0 := by
      dsimp only
      rcases hI.hx1 with hl | ⟨hd, _, h1⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact h1⟩
    hx1 := by
      dsimp only
      rcases hI.hx2 with hl | ⟨hd, _, h1, h2⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact h1, by rw [hdx_bits.2.1]; exact h2⟩
    hx2 := by
      dsimp only
      rcases hI.hx3 with hl | ⟨hd, _, h1, h2, h3⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact h1, by rw [hdx_bits.2.1]; exact h2, by rw [hdx_bits.2.2.1]; exact h3⟩
    hx3 := by dsimp only; left; simp [show a + 1 - 1 = a by omega, hch]
    hy0 := by
      dsimp only
      rcases hI.hy0 with hl | ⟨hd, h0⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact hly0 h0⟩
    hy1 := by
      dsimp only
      rcases hI.hy1 with hl | ⟨hd, h0, h1⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact hly0 h0, by rw [hdy_bits.2.1]; exact hly1 h0 h1⟩
    hy2 := by
      dsimp only
      rcases hI.hy2 with hl | ⟨hd, h0, h1, h2⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact hly0 h0, by rw [hdy_bits.2.1]; exact hly1 h0 h1, by rw [hdy_bits.2.2]; exact hly2 h0 h1 h2⟩
    hV := fun c hc => by
      dsimp only at hc; rw [getBit4_mkMask4] at hc
      match c with
      | ⟨0, _⟩ => exact hV_one 0 hc
      | ⟨1, _⟩ => exact hV_one 1 hc
      | ⟨2, _⟩ => exact hV_one 2 hc
      | ⟨3, _⟩ => exact hV_one 3 hc
    hUphase := fun _ => by simp only [Nat.add_sub_cancel]; exact hL.symm
    hU := fun c hc => by
      dsimp only at hc; rw [getBit4_mkMask4] at hc
      match c with
      | ⟨0, _⟩ => exact hU_one 0 hc
      | ⟨1, _⟩ => exact hU_one 1 hc
      | ⟨2, _⟩ => exact hU_one 2 hc
      | ⟨3, _⟩ => exact hU_one 3 hc
  }

/-- Covering step for RIGHT(`d`). -/
lemma stepRawSt_right_inv {Xt Yt : List (Fin 4)} {a b : Nat} {s : RawSt} {d : Fin 4}
    (hI : Inv Xt Yt a b s) (hb : b < Yt.length) (hch : Yt[b] = d)
    (hL : dpL Xt Yt a (b + 1) = dpL Xt Yt a b)
    (hup : dpL Xt Yt (a - 1) (b + 1) < dpL Xt Yt a (b + 1))
    (hfut : HasFutureDiag Xt Yt a (b + 1)) :
    ∃ s', stepRawSt s (.right d) = some s' ∧ Inv Xt Yt a (b + 1) s' := by
  have ha4 := hI.ha4; have haLen := hI.haLen; have hb4 := hI.hb4
  have htake : Yt.take (b + 1) = Yt.take b ++ [d] := by rw [take_succ_eq_append hb, hch]
  have hum0 : s.um = 0 := by
    by_contra hne
    have hprev := hI.hUphase hne
    have hm := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := a - 1) (a₂ := a - 1) (b₁ := b) (b₂ := b + 1)
      (Nat.le_refl _) (Nat.le_succ b)
    omega
  have hcb := colExt_bounds hI d
  have hcd := colExt_diffs s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val
  let cl := colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val
  have hL_app : lcsLen (Xt.take a) (Yt.take b ++ [d]) = dpL Xt Yt a b := by
    rw [← htake]; exact hL
  have hcl4 : cl.2.2.2.2 = 4 := by
    have h1 := hcb.2.2.2.2
    have h2 := hcd.2.2.2.2.2.2.2.2
    change dpL Xt Yt a b + cl.2.2.2.2 ≤ lcsLen (Xt.take a) (Yt.take b ++ [d]) + 4 at h1
    change 4 ≤ cl.2.2.2.2 at h2
    omega
  have hcl3 : cl.2.2.2.1 < 4 := by
    have h1 := hcb.2.2.2.1
    change dpL Xt Yt a b + cl.2.2.2.1 ≤ lcsLen (Xt.take (a - 1)) (Yt.take b ++ [d]) + 4 at h1
    have hdp : dpL Xt Yt (a - 1) (b + 1) = lcsLen (Xt.take (a - 1)) (Yt.take b ++ [d]) := by unfold dpL; rw [htake]
    omega
  have hguard : (s.um != 0 || (cl.2.2.2.2 != 4) || decide (cl.2.2.2.1 ≥ 4)) = false := by
    have hge : ¬ (cl.2.2.2.1 ≥ 4) := by omega
    simp [hum0, hcl4, hge]
  let veF : Fin 4 → Bool := fun c =>
    getBit4 s.vm c.val || decide ((rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c.val).2.2.2 ≥ 5) || (d.val == c.val)
  have hstep_eq : stepRawSt s (.right d) =
      closeRawSt s.x0 s.x1 s.x2 s.x3 s.y1 s.y2 d.val
        (cl.2.1 - cl.1 == 1) (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1)
        (getBit4 s.dym 1) (getBit4 s.dym 2) false
        (mkMask4 (veF 0) (veF 1) (veF 2) (veF 3))
        0 := by
    unfold stepRawSt; dsimp only
    change (if (s.um != 0 || (cl.2.2.2.2 != 4) || decide (cl.2.2.2.1 ≥ 4)) = true then none else _) = _
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep_eq]
  have hdiff := diff4_eq ⟨hcd.1, hcd.2.1⟩ ⟨hcd.2.2.1, hcd.2.2.2.1⟩ ⟨hcd.2.2.2.2.1, hcd.2.2.2.2.2.1⟩ ⟨hcd.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.1⟩ hcl4
  have hdx_bits :
      getBit4 (mkMask4 (cl.2.1 - cl.1 == 1) (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1)) 0 = (cl.2.1 - cl.1 == 1) ∧
      getBit4 (mkMask4 (cl.2.1 - cl.1 == 1) (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1)) 1 = (cl.2.2.1 - cl.2.1 == 1) ∧
      getBit4 (mkMask4 (cl.2.1 - cl.1 == 1) (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1)) 2 = (cl.2.2.2.1 - cl.2.2.1 == 1) ∧
      getBit4 (mkMask4 (cl.2.1 - cl.1 == 1) (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1)) 3 = (cl.2.2.2.2 - cl.2.2.2.1 == 1) :=
    ⟨getBit4_mkMask4 _ _ _ _ 0, getBit4_mkMask4 _ _ _ _ 1, getBit4_mkMask4 _ _ _ _ 2, getBit4_mkMask4 _ _ _ _ 3⟩
  have hdy_bits :
      getBit4 (mkMask3 (getBit4 s.dym 1) (getBit4 s.dym 2) false) 0 = getBit4 s.dym 1 ∧
      getBit4 (mkMask3 (getBit4 s.dym 1) (getBit4 s.dym 2) false) 1 = getBit4 s.dym 2 ∧
      getBit4 (mkMask3 (getBit4 s.dym 1) (getBit4 s.dym 2) false) 2 = false := by
    cases getBit4 s.dym 1 <;> cases getBit4 s.dym 2 <;> decide
  have hlx := colExt_lead1 s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) d.val
  have hlx0 := hlx.1
  have hlx1 := hlx.2.1
  have hlx2 := hlx.2.2.1
  have hlx3 := hlx.2.2.2
  have hV_one : ∀ c : Fin 4, veF c = true →
      dpL Xt Yt a (b + 1) + 1 ≤ lcsLen (Xt.take a ++ [c]) (Yt.take (b + 1)) := by
    intro c hc
    have hmono : lcsLen (Xt.take a ++ [c]) (Yt.take b) ≤ lcsLen (Xt.take a ++ [c]) (Yt.take (b + 1)) :=
      lcsLen_mono (List.Sublist.refl (Xt.take a ++ [c])) (List.take_sublist_take_left (Nat.le_succ b))
    simp only [veF, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h1 | h2) | h3
    · have := hI.hV c h1; omega
    · have := (rowExt_bounds hI c).2.2.2; omega
    · have hcd : c = d := Fin.ext h3.symm
      subst hcd
      rw [htake, lcsLen_concat_same]
      unfold dpL at hL ⊢; omega
  refine closeRawSt_inv ?_ (Or.inl hfut)
  refine {
    valid := ⟨hI.valid.1, hI.valid.2.1, hI.valid.2.2.1, hI.valid.2.2.2.1,
      hI.valid.2.2.2.2.2.1, hI.valid.2.2.2.2.2.2.1, Nat.le_of_lt d.isLt,
      mkMask4_lt_16 _ _ _ _, mkMask3_lt_8 _ _ _, mkMask4_lt_16 _ _ _ _, Nat.zero_lt_succ 15⟩
    ha4 := ha4
    haLen := haLen
    hb4 := by omega
    hbLen := by omega
    col3 := by
      dsimp only; rw [hdx_bits.2.2.2, hdiff.1]
      have h1 := hcb.2.2.2.1; change dpL Xt Yt a b + cl.2.2.2.1 ≤ lcsLen (Xt.take (a - 1)) (Yt.take b ++ [d]) + 4 at h1
      have hdp : dpL Xt Yt (a - 1) (b + 1) = lcsLen (Xt.take (a - 1)) (Yt.take b ++ [d]) := by unfold dpL; rw [htake]
      omega
    col2 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdiff.2.1]
      have h1 := hcb.2.2.1; change dpL Xt Yt a b + cl.2.2.1 ≤ lcsLen (Xt.take (a - 2)) (Yt.take b ++ [d]) + 4 at h1
      have hdp : dpL Xt Yt (a - 2) (b + 1) = lcsLen (Xt.take (a - 2)) (Yt.take b ++ [d]) := by unfold dpL; rw [htake]
      omega
    col1 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdx_bits.2.1, hdiff.2.2.1]
      have h1 := hcb.2.1; change dpL Xt Yt a b + cl.2.1 ≤ lcsLen (Xt.take (a - 3)) (Yt.take b ++ [d]) + 4 at h1
      have hdp : dpL Xt Yt (a - 3) (b + 1) = lcsLen (Xt.take (a - 3)) (Yt.take b ++ [d]) := by unfold dpL; rw [htake]
      omega
    col0 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdx_bits.2.1, hdx_bits.1, hdiff.2.2.2]
      have h1 := hcb.1; change dpL Xt Yt a b + cl.1 ≤ lcsLen (Xt.take (a - 4)) (Yt.take b ++ [d]) + 4 at h1
      have hdp : dpL Xt Yt (a - 4) (b + 1) = lcsLen (Xt.take (a - 4)) (Yt.take b ++ [d]) := by unfold dpL; rw [htake]
      omega
    row2 := by dsimp only; rw [hdy_bits.2.2]; change dpL Xt Yt _ _ + (4 - 0) ≤ _ + 4; simp only [Nat.sub_zero, Nat.add_sub_cancel]; omega
    row1 := by
      dsimp only; rw [hdy_bits.2.2, hdy_bits.2.1]; rw [show b2n false = 0 from rfl, Nat.sub_zero]
      have hsub : b + 1 - 2 = b - 1 := by omega
      rw [hsub]; have := hI.row2; omega
    row0 := by
      dsimp only; rw [hdy_bits.2.2, hdy_bits.2.1, hdy_bits.1]; rw [show b2n false = 0 from rfl, Nat.sub_zero]
      have hsub : b + 1 - 3 = b - 2 := by omega
      rw [hsub]; have := hI.row1; omega
    hx0 := by
      dsimp only
      rcases hI.hx0 with hl | ⟨hd, h0⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx0 h0⟩
    hx1 := by
      dsimp only
      rcases hI.hx1 with hl | ⟨hd, h0, h1⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx0 h0, by rw [hdx_bits.2.1]; exact hlx1 h0 h1⟩
    hx2 := by
      dsimp only
      rcases hI.hx2 with hl | ⟨hd, h0, h1, h2⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx0 h0, by rw [hdx_bits.2.1]; exact hlx1 h0 h1, by rw [hdx_bits.2.2.1]; exact hlx2 h0 h1 h2⟩
    hx3 := by
      dsimp only
      rcases hI.hx3 with hl | ⟨hd, h0, h1, h2, h3⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx0 h0, by rw [hdx_bits.2.1]; exact hlx1 h0 h1, by rw [hdx_bits.2.2.1]; exact hlx2 h0 h1 h2, by rw [hdx_bits.2.2.2]; exact hlx3 h0 h1 h2 h3⟩
    hy0 := by
      dsimp only
      rcases hI.hy1 with hl | ⟨hd, _, h1⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact h1⟩
    hy1 := by
      dsimp only
      rcases hI.hy2 with hl | ⟨hd, _, h1, h2⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact h1, by rw [hdy_bits.2.1]; exact h2⟩
    hy2 := by dsimp only; left; simp [show b + 1 - 1 = b by omega, hch]
    hV := fun c hc => by
      dsimp only at hc; rw [getBit4_mkMask4] at hc
      match c with
      | ⟨0, _⟩ => exact hV_one 0 hc
      | ⟨1, _⟩ => exact hV_one 1 hc
      | ⟨2, _⟩ => exact hV_one 2 hc
      | ⟨3, _⟩ => exact hV_one 3 hc
    hUphase := fun h => absurd rfl h
    hU := fun c hc => by match c with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [getBit4] at hc
  }

/-- Covering step for DIAG(`c`). -/
lemma stepRawSt_diag_inv {Xt Yt : List (Fin 4)} {a b : Nat} {s : RawSt} {c : Fin 4}
    (hI : Inv Xt Yt a b s) (ha : a < Xt.length) (hb : b < Yt.length)
    (hchX : Xt[a] = c) (hchY : Yt[b] = c)
    (hLx : dpL Xt Yt (a + 1) b = dpL Xt Yt a b)
    (hLy : dpL Xt Yt a (b + 1) = dpL Xt Yt a b)
    (hLd : dpL Xt Yt (a + 1) (b + 1) = dpL Xt Yt a b + 1) :
    ∃ s', stepRawSt s (.diag c) = some s' ∧ Inv Xt Yt (a + 1) (b + 1) s' := by
  have ha4 := hI.ha4; have hb4 := hI.hb4
  have htakeX : Xt.take (a + 1) = Xt.take a ++ [c] := by rw [take_succ_eq_append ha, hchX]
  have htakeY : Yt.take (b + 1) = Yt.take b ++ [c] := by rw [take_succ_eq_append hb, hchY]
  have hLx_app : lcsLen (Xt.take a ++ [c]) (Yt.take b) = dpL Xt Yt a b := by rw [← htakeX]; exact hLx
  have hLy_app : lcsLen (Xt.take a) (Yt.take b ++ [c]) = dpL Xt Yt a b := by rw [← htakeY]; exact hLy
  have hrb := rowExt_bounds hI c
  have hcb := colExt_bounds hI c
  have hrd := rowExt_diffs s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c.val
  have hcd := colExt_diffs s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) c.val
  let rw := rowExt s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c.val
  let cl := colExt s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) c.val
  have hrw3 : rw.2.2.2 = 4 := by
    have h1 := hrb.2.2.2; have h2 := hrd.2.2.2.2.2.2
    change dpL Xt Yt a b + rw.2.2.2 ≤ lcsLen (Xt.take a ++ [c]) (Yt.take b) + 4 at h1
    change 4 ≤ rw.2.2.2 at h2; omega
  have hcl4 : cl.2.2.2.2 = 4 := by
    have h1 := hcb.2.2.2.2; have h2 := hcd.2.2.2.2.2.2.2.2
    change dpL Xt Yt a b + cl.2.2.2.2 ≤ lcsLen (Xt.take a) (Yt.take b ++ [c]) + 4 at h1
    change 4 ≤ cl.2.2.2.2 at h2; omega
  have hv_false : getBit4 s.vm c.val = false := by
    by_contra hne
    have ht : getBit4 s.vm c.val = true := by cases h : getBit4 s.vm c.val <;> simp_all
    have h1 := hI.hV c ht; omega
  have hu_false : getBit4 s.um c.val = false := by
    by_contra hne
    have ht : getBit4 s.um c.val = true := by cases h : getBit4 s.um c.val <;> simp_all
    rcases hI.hU c ht with h1 | h2 <;> omega
  have hguard : (getBit4 s.vm c.val || decide (rw.2.2.2 ≥ 5) ||
      (getBit4 s.um c.val || decide (cl.2.2.2.2 ≥ 5)) ||
      (rw.2.2.2 != 4) || (cl.2.2.2.2 != 4)) = false := by
    simp [hv_false, hu_false, hrw3, hcl4]
  have hstep_eq : stepRawSt s (.diag c) =
      closeRawSt s.x1 s.x2 s.x3 c.val s.y1 s.y2 c.val
        (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1) true
        (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1) true
        0 0 := by
    unfold stepRawSt; dsimp only
    change (if (getBit4 s.vm c.val || decide (rw.2.2.2 ≥ 5) ||
      (getBit4 s.um c.val || decide (cl.2.2.2.2 ≥ 5)) ||
      (rw.2.2.2 != 4) || (cl.2.2.2.2 != 4)) = true then none else _) = _
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep_eq]
  have hdiffR := diff3_eq ⟨hrd.1, hrd.2.1⟩ ⟨hrd.2.2.1, hrd.2.2.2.1⟩ ⟨hrd.2.2.2.2.1, hrd.2.2.2.2.2.1⟩ hrw3
  have hdiffC := diff4_eq ⟨hcd.1, hcd.2.1⟩ ⟨hcd.2.2.1, hcd.2.2.2.1⟩ ⟨hcd.2.2.2.2.1, hcd.2.2.2.2.2.1⟩ ⟨hcd.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.1⟩ hcl4
  have hdx_bits :
      getBit4 (mkMask4 (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1) true) 0 = (cl.2.2.1 - cl.2.1 == 1) ∧
      getBit4 (mkMask4 (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1) true) 1 = (cl.2.2.2.1 - cl.2.2.1 == 1) ∧
      getBit4 (mkMask4 (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1) true) 2 = (cl.2.2.2.2 - cl.2.2.2.1 == 1) ∧
      getBit4 (mkMask4 (cl.2.2.1 - cl.2.1 == 1) (cl.2.2.2.1 - cl.2.2.1 == 1) (cl.2.2.2.2 - cl.2.2.2.1 == 1) true) 3 = true :=
    ⟨getBit4_mkMask4 _ _ _ _ 0, getBit4_mkMask4 _ _ _ _ 1, getBit4_mkMask4 _ _ _ _ 2, getBit4_mkMask4 _ _ _ _ 3⟩
  have hdy_bits :
      getBit4 (mkMask3 (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1) true) 0 = (rw.2.2.1 - rw.2.1 == 1) ∧
      getBit4 (mkMask3 (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1) true) 1 = (rw.2.2.2 - rw.2.2.1 == 1) ∧
      getBit4 (mkMask3 (rw.2.2.1 - rw.2.1 == 1) (rw.2.2.2 - rw.2.2.1 == 1) true) 2 = true := by
    cases (rw.2.2.1 - rw.2.1 == 1) <;> cases (rw.2.2.2 - rw.2.2.1 == 1) <;> decide
  have hlx := colExt_lead1 s.x0 s.x1 s.x2 s.x3 (getBit4 s.dxm 0) (getBit4 s.dxm 1) (getBit4 s.dxm 2) (getBit4 s.dxm 3) c.val
  have hlx1 := hlx.2.1
  have hlx2 := hlx.2.2.1
  have hlx3 := hlx.2.2.2
  have hly := rowExt_lead1 s.y0 s.y1 s.y2 (getBit4 s.dym 0) (getBit4 s.dym 1) (getBit4 s.dym 2) c.val
  have hly1 := hly.2.1
  have hly2 := hly.2.2
  refine closeRawSt_inv ?_ (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  refine {
    valid := ⟨hI.valid.2.1, hI.valid.2.2.1, hI.valid.2.2.2.1, Nat.le_of_lt c.isLt,
      hI.valid.2.2.2.2.2.1, hI.valid.2.2.2.2.2.2.1, Nat.le_of_lt c.isLt,
      mkMask4_lt_16 _ _ _ _, mkMask3_lt_8 _ _ _, Nat.zero_lt_succ 15, Nat.zero_lt_succ 15⟩
    ha4 := by omega
    haLen := by omega
    hb4 := by omega
    hbLen := by omega
    col3 := by dsimp only; rw [hdx_bits.2.2.2]; rw [show b2n true = 1 from rfl, Nat.add_sub_cancel]; omega
    col2 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1]
      have h1 : dpL Xt Yt a b + cl.2.2.2.1 ≤ lcsLen (Xt.take (a - 1)) (Yt.take b ++ [c]) + 4 := hcb.2.2.2.1
      have h2 : 4 - b2n (cl.2.2.2.2 - cl.2.2.2.1 == 1) = cl.2.2.2.1 := hdiffC.1
      have hae : a + 1 - 2 = a - 1 := by omega
      have hdp : dpL Xt Yt (a - 1) (b + 1) = lcsLen (Xt.take (a - 1)) (Yt.take b ++ [c]) := by unfold dpL; rw [htakeY]
      rw [hae, show b2n true = 1 from rfl]; omega
    col1 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdx_bits.2.1]
      have h1 : dpL Xt Yt a b + cl.2.2.1 ≤ lcsLen (Xt.take (a - 2)) (Yt.take b ++ [c]) + 4 := hcb.2.2.1
      have h2 : 4 - b2n (cl.2.2.2.2 - cl.2.2.2.1 == 1) - b2n (cl.2.2.2.1 - cl.2.2.1 == 1) = cl.2.2.1 := hdiffC.2.1
      have hae : a + 1 - 3 = a - 2 := by omega
      have hdp : dpL Xt Yt (a - 2) (b + 1) = lcsLen (Xt.take (a - 2)) (Yt.take b ++ [c]) := by unfold dpL; rw [htakeY]
      rw [hae, show b2n true = 1 from rfl]; omega
    col0 := by
      dsimp only; rw [hdx_bits.2.2.2, hdx_bits.2.2.1, hdx_bits.2.1, hdx_bits.1]
      have h1 : dpL Xt Yt a b + cl.2.1 ≤ lcsLen (Xt.take (a - 3)) (Yt.take b ++ [c]) + 4 := hcb.2.1
      have h2 : 4 - b2n (cl.2.2.2.2 - cl.2.2.2.1 == 1) - b2n (cl.2.2.2.1 - cl.2.2.1 == 1) - b2n (cl.2.2.1 - cl.2.1 == 1) = cl.2.1 := hdiffC.2.2.1
      have hae : a + 1 - 4 = a - 3 := by omega
      have hdp : dpL Xt Yt (a - 3) (b + 1) = lcsLen (Xt.take (a - 3)) (Yt.take b ++ [c]) := by unfold dpL; rw [htakeY]
      rw [hae, show b2n true = 1 from rfl]; omega
    row2 := by dsimp only; rw [hdy_bits.2.2]; rw [show b2n true = 1 from rfl, Nat.add_sub_cancel]; omega
    row1 := by
      dsimp only; rw [hdy_bits.2.2, hdy_bits.2.1]
      have h1 : dpL Xt Yt a b + rw.2.2.1 ≤ lcsLen (Xt.take a ++ [c]) (Yt.take (b - 1)) + 4 := hrb.2.2.1
      have h2 : 4 - b2n (rw.2.2.2 - rw.2.2.1 == 1) = rw.2.2.1 := hdiffR.1
      have hbe : b + 1 - 2 = b - 1 := by omega
      have hdp : dpL Xt Yt (a + 1) (b - 1) = lcsLen (Xt.take a ++ [c]) (Yt.take (b - 1)) := by unfold dpL; rw [htakeX]
      rw [hbe, show b2n true = 1 from rfl]; omega
    row0 := by
      dsimp only; rw [hdy_bits.2.2, hdy_bits.2.1, hdy_bits.1]
      have h1 : dpL Xt Yt a b + rw.2.1 ≤ lcsLen (Xt.take a ++ [c]) (Yt.take (b - 2)) + 4 := hrb.2.1
      have h2 : 4 - b2n (rw.2.2.2 - rw.2.2.1 == 1) - b2n (rw.2.2.1 - rw.2.1 == 1) = rw.2.1 := hdiffR.2.1
      have hbe : b + 1 - 3 = b - 2 := by omega
      have hdp : dpL Xt Yt (a + 1) (b - 2) = lcsLen (Xt.take a ++ [c]) (Yt.take (b - 2)) := by unfold dpL; rw [htakeX]
      rw [hbe, show b2n true = 1 from rfl]; omega
    hx0 := by
      dsimp only
      rcases hI.hx1 with hl | ⟨hd, h0, h1⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx1 h0 h1⟩
    hx1 := by
      dsimp only
      rcases hI.hx2 with hl | ⟨hd, h0, h1, h2⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx1 h0 h1, by rw [hdx_bits.2.1]; exact hlx2 h0 h1 h2⟩
    hx2 := by
      dsimp only
      rcases hI.hx3 with hl | ⟨hd, h0, h1, h2, h3⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdx_bits.1]; exact hlx1 h0 h1, by rw [hdx_bits.2.1]; exact hlx2 h0 h1 h2, by rw [hdx_bits.2.2.1]; exact hlx3 h0 h1 h2 h3⟩
    hx3 := by dsimp only; left; simp [show a + 1 - 1 = a by omega, hchX]
    hy0 := by
      dsimp only
      rcases hI.hy1 with hl | ⟨hd, h0, h1⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact hly1 h0 h1⟩
    hy1 := by
      dsimp only
      rcases hI.hy2 with hl | ⟨hd, h0, h1, h2⟩
      · left; exact hl.trans (congrArg Fin.val (by congr 1))
      · exact Or.inr ⟨hd, by rw [hdy_bits.1]; exact hly1 h0 h1, by rw [hdy_bits.2.1]; exact hly2 h0 h1 h2⟩
    hy2 := by dsimp only; left; simp [show b + 1 - 1 = b by omega, hchY]
    hV := fun d hd => by match d with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [getBit4] at hd
    hUphase := fun h => absurd rfl h
    hU := fun d hd => by match d with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [getBit4] at hd
  }

/-- Execute raw transitions `stepRawSt` along a list of `Move`s. -/
def runRawSt : RawSt → List Move → Option RawSt
  | s, [] => some s
  | s, m :: ms =>
    match stepRawSt s m with
    | none => none
    | some s' => runRawSt s' ms

/-- Inductive predicate: `ms` ends with a `Move.diag` step (or is empty). -/
def EndsWithDiag : List Move → Prop
  | [] => True
  | [m] => m.isDiag = true
  | _ :: m :: rest => EndsWithDiag (m :: rest)

lemma endsWithDiag_pos_diags : ∀ ms : List Move, ms ≠ [] → EndsWithDiag ms → 1 ≤ countDiags ms
  | [], hne, _ => absurd rfl hne
  | [.diag _], _, _ => by simp [countDiags]
  | [.down _], _, he => by simp [EndsWithDiag, Move.isDiag] at he
  | [.right _], _, he => by simp [EndsWithDiag, Move.isDiag] at he
  | m :: m2 :: rest, _, he => by
    have ih := endsWithDiag_pos_diags (m2 :: rest) (List.cons_ne_nil _ _) he
    cases m <;> simp only [countDiags] <;> omega

lemma endsWithDiag_implies_pos_diags {m : Move} {ms : List Move}
    (he : EndsWithDiag (m :: ms)) (hnd : ¬ m.isDiag = true) :
    1 ≤ countDiags ms := by
  cases ms with
  | nil => exact absurd he hnd
  | cons m2 rest => exact endsWithDiag_pos_diags (m2 :: rest) (List.cons_ne_nil _ _) he

/-- Main covering induction: any `CanonWalk` ending with a `DIAG` step is accepted by `runRawSt`. -/
lemma runRawSt_of_canonWalk {Xt Yt : List (Fin 4)} {a b a' b' : Nat} {ms : List Move}
    (hw : CanonWalk Xt Yt a b a' b' ms) (he : EndsWithDiag ms) {s : RawSt}
    (hI : Inv Xt Yt a b s) :
    ∃ s', runRawSt s ms = some s' ∧ Inv Xt Yt a' b' s' := by
  induction hw generalizing s with
  | nil => exact ⟨s, rfl, hI⟩
  | @down a b a' b' d rest ha hch hL hrest ih =>
    have hd_pos : 1 ≤ countDiags rest := endsWithDiag_implies_pos_diags he (by simp [Move.isDiag])
    have hfut : HasFutureDiag Xt Yt (a + 1) b := hasFutureDiag_of_canonWalk hrest hd_pos
    obtain ⟨s₁, hs₁, hI₁⟩ := stepRawSt_down_inv hI ha hch hL hfut
    have he' : EndsWithDiag rest := by cases rest with | nil => trivial | cons _ _ => exact he
    obtain ⟨s₂, hs₂, hI₂⟩ := ih he' hI₁
    exact ⟨s₂, by simp [runRawSt, hs₁, hs₂], hI₂⟩
  | @right a b a' b' d rest hb hch hL hup hrest ih =>
    have hd_pos : 1 ≤ countDiags rest := endsWithDiag_implies_pos_diags he (by simp [Move.isDiag])
    have hfut : HasFutureDiag Xt Yt a (b + 1) := hasFutureDiag_of_canonWalk hrest hd_pos
    obtain ⟨s₁, hs₁, hI₁⟩ := stepRawSt_right_inv hI hb hch hL hup hfut
    have he' : EndsWithDiag rest := by cases rest with | nil => trivial | cons _ _ => exact he
    obtain ⟨s₂, hs₂, hI₂⟩ := ih he' hI₁
    exact ⟨s₂, by simp [runRawSt, hs₁, hs₂], hI₂⟩
  | @diag a b a' b' c rest ha hb hchX hchY hLx hLy hLd hrest ih =>
    obtain ⟨s₁, hs₁, hI₁⟩ := stepRawSt_diag_inv hI ha hb hchX hchY hLx hLy hLd
    have he' : EndsWithDiag rest := by cases rest with | nil => trivial | cons _ _ => exact he
    obtain ⟨s₂, hs₂, hI₂⟩ := ih he' hI₁
    exact ⟨s₂, by simp [runRawSt, hs₁, hs₂], hI₂⟩

lemma endsWithDiag_append_diag (ms : List Move) (c : Fin 4) :
    EndsWithDiag (ms ++ [.diag c]) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases rest with
    | nil => rfl
    | cons m2 rest' => exact ih

/-- Master Covering Theorem for `S**^{red}(4,3)`:
Every pair `(X, Y)` with `1 ≤ ℓ ≤ lcsLen X Y` admits a raw accepted move sequence `ms` from
`startSt` with `countDiags ms = ℓ`, reconstructing prefixes `(X.take i*, Y.take j*)`
with `i* ≤ X.length`, `j* ≤ Y.length`. -/
theorem exists_accepted_raw_path {X Y : List (Fin 4)} {ℓ : Nat}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ lcsLen X Y) :
    ∃ (ms : List Move) (sEnd : RawSt),
      runRawSt startSt ms = some sEnd ∧
      countDiags ms = ℓ ∧
      (movesToXY ms).1.length ≤ X.length ∧
      (movesToXY ms).2.length ≤ Y.length ∧
      X.take (movesToXY ms).1.length = (movesToXY ms).1 ∧
      Y.take (movesToXY ms).2.length = (movesToXY ms).2 := by
  obtain ⟨i, j, hi1, hiLen, hj1, hjLen, hij_eq, hup, hleft⟩ := exists_minimal_diag hℓ1 hℓ
  set Xt := List.replicate 4 (0 : Fin 4) ++ X
  set Yt := List.replicate 4 (0 : Fin 4) ++ Y
  have hL_ij : dpL Xt Yt (4 + i) (4 + j) = 4 + ℓ := by
    unfold dpL; rw [lcsLen_replicate_prefix_add, hij_eq]
  have hL_up : dpL Xt Yt (4 + (i - 1)) (4 + j) < 4 + ℓ := by
    unfold dpL; rw [lcsLen_replicate_prefix_add]; omega
  have hL_left : dpL Xt Yt (4 + i) (4 + (j - 1)) < 4 + ℓ := by
    unfold dpL; rw [lcsLen_replicate_prefix_add]; omega
  have hi_eq : (4 + (i - 1)) + 1 = 4 + i := by omega
  have hj_eq : (4 + (j - 1)) + 1 = 4 + j := by omega
  have ha_lt : 4 + (i - 1) < Xt.length := by simp [Xt]; omega
  have hb_lt : 4 + (j - 1) < Yt.length := by simp [Yt]; omega
  have hdiag := dpL_diag_of_strict (Xt := Xt) (Yt := Yt) (a := 4 + (i - 1)) (b := 4 + (j - 1))
    ha_lt hb_lt (by rw [hi_eq, hj_eq]; omega) (by rw [hi_eq, hj_eq]; omega)
  have hLx : dpL Xt Yt (4 + i) (4 + (j - 1)) = dpL Xt Yt (4 + (i - 1)) (4 + (j - 1)) := by
    have h1 := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := 4 + (i - 1)) (a₂ := 4 + i)
      (b₁ := 4 + (j - 1)) (b₂ := 4 + (j - 1)) (by omega) (Nat.le_refl _)
    rw [hi_eq, hj_eq] at hdiag; omega
  have hLy : dpL Xt Yt (4 + (i - 1)) (4 + j) = dpL Xt Yt (4 + (i - 1)) (4 + (j - 1)) := by
    have h1 := dpL_mono (Xt := Xt) (Yt := Yt) (a₁ := 4 + (i - 1)) (a₂ := 4 + (i - 1))
      (b₁ := 4 + (j - 1)) (b₂ := 4 + j) (Nat.le_refl _) (by omega)
    rw [hi_eq, hj_eq] at hdiag; omega
  obtain ⟨ms0, hms0⟩ := exists_canonWalk_from_four (X := X) (Y := Y)
    ((4 + (i - 1) - 4) + (4 + (j - 1) - 4)) (4 + (i - 1)) (4 + (j - 1)) rfl
    (by omega) (by simp only [List.length_append, List.length_replicate]; omega)
    (by omega) (by simp only [List.length_append, List.length_replicate]; omega)
  let c := Xt[4 + (i - 1)]'ha_lt
  have hstep : CanonWalk Xt Yt (4 + (i - 1)) (4 + (j - 1)) ((4 + (i - 1)) + 1) ((4 + (j - 1)) + 1) [.diag c] :=
    .diag ha_lt hb_lt rfl hdiag.1.symm
      (by rw [hi_eq]; exact hLx) (by rw [hj_eq]; exact hLy)
      hdiag.2 (.nil _ _)
  rw [hi_eq, hj_eq] at hstep
  set ms := ms0 ++ [.diag c]
  have hwalk : CanonWalk Xt Yt 4 4 (4 + i) (4 + j) ms := canonWalk_append hms0 hstep
  have hend : EndsWithDiag ms := endsWithDiag_append_diag ms0 c
  obtain ⟨sEnd, hrun, _⟩ := runRawSt_of_canonWalk hwalk hend (startSt_inv X Y)
  have hdiags : countDiags ms = ℓ := by
    have hd := canonWalk_diags hwalk
    have h44 : dpL Xt Yt 4 4 = 4 := by
      unfold dpL; rw [lcsLen_replicate_prefix_left (h := 4) (Nat.le_refl 4)]; omega
    omega
  have hrec := canonWalk_reconstruct hwalk
  have hprefX : (movesToXY ms).1 = X.take i := by
    have h1 := hrec.1
    have ht4 : Xt.take 4 = List.replicate 4 (0 : Fin 4) := by simp [Xt]
    have ht4i : Xt.take (4 + i) = List.replicate 4 (0 : Fin 4) ++ X.take i := by
      simp only [Xt, List.take_append, List.length_replicate, Nat.add_sub_cancel_left,
        List.take_replicate, Nat.min_eq_right (Nat.le_add_right 4 i)]
    rw [ht4, ht4i] at h1
    exact List.append_cancel_left h1
  have hprefY : (movesToXY ms).2 = Y.take j := by
    have h2 := hrec.2
    have ht4 : Yt.take 4 = List.replicate 4 (0 : Fin 4) := by simp [Yt]
    have ht4j : Yt.take (4 + j) = List.replicate 4 (0 : Fin 4) ++ Y.take j := by
      simp only [Yt, List.take_append, List.length_replicate, Nat.add_sub_cancel_left,
        List.take_replicate, Nat.min_eq_right (Nat.le_add_right 4 j)]
    rw [ht4, ht4j] at h2
    exact List.append_cancel_left h2
  have hlenX : (movesToXY ms).1.length = i := by
    rw [hprefX, List.length_take, Nat.min_eq_left hiLen]
  have hlenY : (movesToXY ms).2.length = j := by
    rw [hprefY, List.length_take, Nat.min_eq_left hjLen]
  exact ⟨ms, sEnd, hrun, hdiags, by omega, by omega, by rw [hlenX, hprefX], by rw [hlenY, hprefY]⟩

end ChvatalSankoff31b

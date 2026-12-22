module

public import ChvatalSankoff31b.Defs
public import Mathlib.Data.List.Sublists

@[expose] public section

namespace ChvatalSankoff31b

open Set

private def lcsSet (u v : List (Fin 4)) : Set ℕ :=
  {k : ℕ | ∃ w : List (Fin 4), w.Sublist u ∧ w.Sublist v ∧ w.length = k}

private lemma lcsSet_nonempty (u v : List (Fin 4)) : (lcsSet u v).Nonempty :=
  ⟨0, [], List.nil_sublist u, List.nil_sublist v, rfl⟩

private lemma lcsSet_bddAbove (u v : List (Fin 4)) : BddAbove (lcsSet u v) :=
  ⟨u.length, fun _ ⟨_, hwu, _, hw⟩ => hw ▸ hwu.length_le⟩

lemma le_lcsLen_of_sublist {u v w : List (Fin 4)} (hu : w.Sublist u) (hv : w.Sublist v) :
    w.length ≤ lcsLen u v :=
  le_csSup (lcsSet_bddAbove u v) ⟨w, hu, hv, rfl⟩

lemma lcsLen_le_iff {u v : List (Fin 4)} {n : ℕ} :
    lcsLen u v ≤ n ↔ ∀ w : List (Fin 4), w.Sublist u → w.Sublist v → w.length ≤ n := by
  constructor
  · intro h w hu hv
    exact (le_lcsLen_of_sublist hu hv).trans h
  · intro h
    exact csSup_le (lcsSet_nonempty u v) (fun _ ⟨w, hu, hv, hw⟩ => hw ▸ h w hu hv)

lemma exists_sublist_eq_lcsLen (u v : List (Fin 4)) :
    ∃ w : List (Fin 4), w.Sublist u ∧ w.Sublist v ∧ w.length = lcsLen u v :=
  Nat.sSup_mem (lcsSet_nonempty u v) (lcsSet_bddAbove u v)

lemma lcsLen_le_left (u v : List (Fin 4)) : lcsLen u v ≤ u.length :=
  lcsLen_le_iff.mpr fun _ hu _ => hu.length_le

lemma lcsLen_le_right (u v : List (Fin 4)) : lcsLen u v ≤ v.length :=
  lcsLen_le_iff.mpr fun _ _ hv => hv.length_le

lemma lcsLen_nil_left (v : List (Fin 4)) : lcsLen [] v = 0 :=
  Nat.eq_zero_of_le_zero (lcsLen_le_left [] v)

lemma lcsLen_nil_right (u : List (Fin 4)) : lcsLen u [] = 0 :=
  Nat.eq_zero_of_le_zero (lcsLen_le_right u [])

lemma lcsLen_mono {u₁ u₂ v₁ v₂ : List (Fin 4)} (hu : u₁.Sublist u₂) (hv : v₁.Sublist v₂) :
    lcsLen u₁ v₁ ≤ lcsLen u₂ v₂ :=
  lcsLen_le_iff.mpr fun _ h1 h2 => le_lcsLen_of_sublist (h1.trans hu) (h2.trans hv)

lemma lcsLen_append_superadd (u₁ u₂ v₁ v₂ : List (Fin 4)) :
    lcsLen u₁ v₁ + lcsLen u₂ v₂ ≤ lcsLen (u₁ ++ u₂) (v₁ ++ v₂) := by
  obtain ⟨w₁, hu₁, hv₁, hl₁⟩ := exists_sublist_eq_lcsLen u₁ v₁
  obtain ⟨w₂, hu₂, hv₂, hl₂⟩ := exists_sublist_eq_lcsLen u₂ v₂
  have h := le_lcsLen_of_sublist (hu₁.append hu₂) (hv₁.append hv₂)
  simpa [List.length_append, hl₁, hl₂] using h

lemma lcsLen_reverse (u v : List (Fin 4)) : lcsLen u.reverse v.reverse = lcsLen u v := by
  apply le_antisymm
  · rw [lcsLen_le_iff]
    intro w hu hv
    have h := le_lcsLen_of_sublist (List.reverse_sublist.mpr hu) (List.reverse_sublist.mpr hv)
    simpa using h
  · rw [lcsLen_le_iff]
    intro w hu hv
    have h := le_lcsLen_of_sublist (List.reverse_sublist.mpr (by simpa using hu))
      (List.reverse_sublist.mpr (by simpa using hv))
    simpa using h

lemma lcsLen_cons_same (c : Fin 4) (u v : List (Fin 4)) :
    lcsLen (c :: u) (c :: v) = lcsLen u v + 1 := by
  apply le_antisymm
  · rw [lcsLen_le_iff]
    intro w hu hv
    cases w with
    | nil => simp
    | cons d w' =>
      by_cases hdc : d = c
      · subst hdc
        have hu' : w'.Sublist u := by
          cases hu with
          | cons _ h => exact (List.sublist_cons_self d w').trans h
          | cons_cons _ h => exact h
        have hv' : w'.Sublist v := by
          cases hv with
          | cons _ h => exact (List.sublist_cons_self d w').trans h
          | cons_cons _ h => exact h
        simpa using Nat.succ_le_succ (le_lcsLen_of_sublist hu' hv')
      · have hu' : (d :: w').Sublist u := by
          cases hu with
          | cons _ h => exact h
          | cons_cons _ _ => exact absurd rfl hdc
        have hv' : (d :: w').Sublist v := by
          cases hv with
          | cons _ h => exact h
          | cons_cons _ _ => exact absurd rfl hdc
        exact (le_lcsLen_of_sublist hu' hv').trans (Nat.le_succ _)
  · obtain ⟨w, hu, hv, hl⟩ := exists_sublist_eq_lcsLen u v
    have h := le_lcsLen_of_sublist (List.Sublist.cons_cons c hu) (List.Sublist.cons_cons c hv)
    simpa [hl] using h

lemma lcsLen_cons_ne {a b : Fin 4} (hab : a ≠ b) (u v : List (Fin 4)) :
    lcsLen (a :: u) (b :: v) = max (lcsLen u (b :: v)) (lcsLen (a :: u) v) := by
  apply le_antisymm
  · rw [lcsLen_le_iff]
    intro w hu hv
    cases w with
    | nil => simp
    | cons d w' =>
      cases hu with
      | cons _ hu' =>
        exact (le_lcsLen_of_sublist hu' hv).trans (le_max_left _ _)
      | cons_cons _ hu' =>
        cases hv with
        | cons _ hv' =>
          exact (le_lcsLen_of_sublist (List.Sublist.cons_cons a hu') hv').trans (le_max_right _ _)
        | cons_cons _ _ => exact absurd rfl hab
  · exact max_le
      (lcsLen_mono (List.sublist_cons_self a u) (List.Sublist.refl _))
      (lcsLen_mono (List.Sublist.refl _) (List.sublist_cons_self b v))

lemma lcsLen_concat_same (c : Fin 4) (u v : List (Fin 4)) :
    lcsLen (u ++ [c]) (v ++ [c]) = lcsLen u v + 1 := by
  rw [← lcsLen_reverse (u ++ [c]) (v ++ [c])]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [lcsLen_cons_same, lcsLen_reverse]

lemma lcsLen_concat_ne {a b : Fin 4} (hab : a ≠ b) (u v : List (Fin 4)) :
    lcsLen (u ++ [a]) (v ++ [b]) = max (lcsLen u (v ++ [b])) (lcsLen (u ++ [a]) v) := by
  rw [← lcsLen_reverse (u ++ [a]) (v ++ [b])]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [lcsLen_cons_ne hab]
  congr 1
  · rw [← lcsLen_reverse u (v ++ [b])]
    simp
  · rw [← lcsLen_reverse (u ++ [a]) v]
    simp

lemma lcsLen_concat_eq (a b : Fin 4) (u v : List (Fin 4)) :
    lcsLen (u ++ [a]) (v ++ [b]) =
      if a = b then lcsLen u v + 1 else max (lcsLen u (v ++ [b])) (lcsLen (u ++ [a]) v) := by
  split_ifs with h
  · subst h; exact lcsLen_concat_same a u v
  · exact lcsLen_concat_ne h u v

lemma lcsLen_concat_le_succ_left (a : Fin 4) (u v : List (Fin 4)) :
    lcsLen (u ++ [a]) v ≤ lcsLen u v + 1 := by
  rw [← lcsLen_reverse (u ++ [a]) v]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [lcsLen_le_iff]
  intro w hu hv
  cases w with
  | nil => simp
  | cons d w' =>
    cases hu with
    | cons _ hu' =>
      have h := le_lcsLen_of_sublist hu' hv
      rw [lcsLen_reverse] at h
      exact h.trans (Nat.le_succ _)
    | cons_cons _ hu' =>
      have h := le_lcsLen_of_sublist hu' ((List.sublist_cons_self a w').trans hv)
      rw [lcsLen_reverse] at h
      simpa using Nat.succ_le_succ h

lemma lcsLen_concat_le_succ_right (b : Fin 4) (u v : List (Fin 4)) :
    lcsLen u (v ++ [b]) ≤ lcsLen u v + 1 := by
  rw [← lcsLen_reverse u (v ++ [b])]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [lcsLen_le_iff]
  intro w hu hv
  cases w with
  | nil => simp
  | cons d w' =>
    cases hv with
    | cons _ hv' =>
      have h := le_lcsLen_of_sublist hu hv'
      rw [lcsLen_reverse] at h
      exact h.trans (Nat.le_succ _)
    | cons_cons _ hv' =>
      have h := le_lcsLen_of_sublist ((List.sublist_cons_self b w').trans hu) hv'
      rw [lcsLen_reverse] at h
      simpa using Nat.succ_le_succ h

lemma lcsLen_diag_of_strict {a b : Fin 4} {u v : List (Fin 4)}
    (hu : lcsLen u (v ++ [b]) < lcsLen (u ++ [a]) (v ++ [b]))
    (hv : lcsLen (u ++ [a]) v < lcsLen (u ++ [a]) (v ++ [b])) :
    a = b ∧ lcsLen (u ++ [a]) (v ++ [b]) = lcsLen u v + 1 := by
  by_cases hab : a = b
  · exact ⟨hab, by subst hab; exact lcsLen_concat_same a u v⟩
  · exfalso
    rw [lcsLen_concat_ne hab] at hu hv
    omega

lemma lcsLen_replicate_append (h : ℕ) (c : Fin 4) (u v : List (Fin 4)) :
    lcsLen (List.replicate h c ++ u) (List.replicate h c ++ v) = h + lcsLen u v := by
  induction h with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, lcsLen_cons_same, ih]
    omega

private lemma replicate_sublist_of_le {m n : ℕ} (h : m ≤ n) (c : Fin 4) :
    (List.replicate m c).Sublist (List.replicate n c) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih => exact ih.trans (List.sublist_cons_self c _)

lemma lcsLen_replicate_prefix_left {h a b : ℕ} {c : Fin 4} {X Y : List (Fin 4)}
    (ha : a ≤ h) :
    lcsLen ((List.replicate h c ++ X).take a) ((List.replicate h c ++ Y).take b) = min a b := by
  have h1 : (List.replicate h c ++ X).take a = List.replicate a c := by
    rw [List.take_append_of_le_length (by simp [ha]), List.take_replicate, Nat.min_eq_left ha]
  rw [h1]
  apply le_antisymm
  · exact le_min (by simpa using lcsLen_le_left (List.replicate a c) _)
      (by
        have hlen := lcsLen_le_right (List.replicate a c) ((List.replicate h c ++ Y).take b)
        exact hlen.trans (by rw [List.length_take]; exact Nat.min_le_left _ _))
  · have hsub1 : (List.replicate (min a b) c).Sublist (List.replicate a c) :=
      replicate_sublist_of_le (Nat.min_le_left a b) c
    have hmb : min a b ≤ h := (Nat.min_le_left a b).trans ha
    have hmb2 : min a b ≤ b := Nat.min_le_right a b
    have hsub2 : (List.replicate (min a b) c).Sublist ((List.replicate h c ++ Y).take b) := by
      have htake_pref : List.replicate (min a b) c =
          ((List.replicate h c ++ Y).take b).take (min a b) := by
        rw [List.take_take, Nat.min_eq_left hmb2,
            List.take_append_of_le_length (by simp [hmb]),
            List.take_replicate, Nat.min_eq_left hmb]
      rw [htake_pref]
      exact List.take_sublist _ _
    simpa using le_lcsLen_of_sublist hsub1 hsub2

lemma lcsLen_replicate_prefix_right {h a b : ℕ} {c : Fin 4} {X Y : List (Fin 4)}
    (hb : b ≤ h) :
    lcsLen ((List.replicate h c ++ X).take a) ((List.replicate h c ++ Y).take b) = min a b := by
  have h1 : (List.replicate h c ++ Y).take b = List.replicate b c := by
    rw [List.take_append_of_le_length (by simp [hb]), List.take_replicate, Nat.min_eq_left hb]
  rw [h1]
  apply le_antisymm
  · exact le_min
      (by
        have hlen := lcsLen_le_left ((List.replicate h c ++ X).take a) (List.replicate b c)
        exact hlen.trans (by rw [List.length_take]; exact Nat.min_le_left _ _))
      (by simpa using lcsLen_le_right _ (List.replicate b c))
  · have hsub2 : (List.replicate (min a b) c).Sublist (List.replicate b c) :=
      replicate_sublist_of_le (Nat.min_le_right a b) c
    have hmb : min a b ≤ h := (Nat.min_le_right a b).trans hb
    have hmb1 : min a b ≤ a := Nat.min_le_left a b
    have hsub1 : (List.replicate (min a b) c).Sublist ((List.replicate h c ++ X).take a) := by
      have htake_pref : List.replicate (min a b) c =
          ((List.replicate h c ++ X).take a).take (min a b) := by
        rw [List.take_take, Nat.min_eq_left hmb1,
            List.take_append_of_le_length (by simp [hmb]),
            List.take_replicate, Nat.min_eq_left hmb]
      rw [htake_pref]
      exact List.take_sublist _ _
    simpa using le_lcsLen_of_sublist hsub1 hsub2

lemma lcsLen_replicate_prefix_add (h i j : ℕ) (c : Fin 4) (X Y : List (Fin 4)) :
    lcsLen ((List.replicate h c ++ X).take (h + i))
           ((List.replicate h c ++ Y).take (h + j)) =
      h + lcsLen (X.take i) (Y.take j) := by
  have hx : (List.replicate h c ++ X).take (h + i) = List.replicate h c ++ X.take i := by
    rw [List.take_append]; simp
  have hy : (List.replicate h c ++ Y).take (h + j) = List.replicate h c ++ Y.take j := by
    rw [List.take_append]; simp
  rw [hx, hy, lcsLen_replicate_append]

end ChvatalSankoff31b

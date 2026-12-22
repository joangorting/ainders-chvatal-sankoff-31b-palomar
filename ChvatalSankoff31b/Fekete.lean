module

public import ChvatalSankoff31b.LcsProps
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace ChvatalSankoff31b

open Finset BigOperators Filter Set
open scoped Topology

lemma expectedLCS4_nonneg (n : ℕ) : 0 ≤ expectedLCS4 n := by
  unfold expectedLCS4
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg; intro x _
    apply Finset.sum_nonneg; intro y _
    exact Nat.cast_nonneg _

lemma expectedLCS4_le_self (n : ℕ) : expectedLCS4 n ≤ (n : ℝ) := by
  unfold expectedLCS4
  have hsum :
      ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ) ≤
        ∑ _x : Fin n → Fin 4, ∑ _y : Fin n → Fin 4, (n : ℝ) := by
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    have hle : lcsLen (List.ofFn x) (List.ofFn y) ≤ n := by
      simpa using lcsLen_le_left (List.ofFn x) (List.ofFn y)
    exact_mod_cast hle
  have hcard :
      ∑ _x : Fin n → Fin 4, ∑ _y : Fin n → Fin 4, (n : ℝ) = ((4 : ℝ) ^ (2 * n)) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [two_mul, pow_add]
    ring
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (2 * n) := by positivity
  calc
    ((4 : ℝ) ^ (2 * n))⁻¹ *
        ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)
      ≤ ((4 : ℝ) ^ (2 * n))⁻¹ * (((4 : ℝ) ^ (2 * n)) * (n : ℝ)) := by
        rw [← hcard]
        exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = (n : ℝ) := by field_simp [hpos.ne']

private def splitFinFun (m n : ℕ) : (Fin (m + n) → Fin 4) ≃ (Fin m → Fin 4) × (Fin n → Fin 4) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin 4))).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Fin 4))

private lemma ofFn_splitFinFun_symm (m n : ℕ) (x₁ : Fin m → Fin 4) (x₂ : Fin n → Fin 4) :
    List.ofFn ((splitFinFun m n).symm (x₁, x₂)) = List.ofFn x₁ ++ List.ofFn x₂ := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.getElem_ofFn]
    have hi : i < m + n := by simpa using hi1
    change Sum.elim x₁ x₂ (finSumFinEquiv.symm ⟨i, hi⟩) = _
    by_cases him : i < m
    · rw [List.getElem_append_left (by simpa using him)]
      simp only [List.getElem_ofFn]
      have hfin : finSumFinEquiv.symm ⟨i, hi⟩ = Sum.inl ⟨i, him⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left]
      rw [hfin]
      rfl
    · have hge : m ≤ i := Nat.le_of_not_lt him
      have hsub : i - m < n := by omega
      rw [List.getElem_append_right (by simpa using hge)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hfin : finSumFinEquiv.symm ⟨i, hi⟩ = Sum.inr ⟨i - m, hsub⟩ := by
        apply finSumFinEquiv.injective
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        ext
        simp only [Fin.natAdd_mk]
        omega
      rw [hfin]
      rfl

lemma expectedLCS4_superadd (m n : ℕ) :
    expectedLCS4 m + expectedLCS4 n ≤ expectedLCS4 (m + n) := by
  unfold expectedLCS4
  have hrewrite :
      ∑ x : Fin (m + n) → Fin 4, ∑ y : Fin (m + n) → Fin 4,
        (lcsLen (List.ofFn x) (List.ofFn y) : ℝ) =
      ∑ x : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ y : (Fin m → Fin 4) × (Fin n → Fin 4),
        (lcsLen (List.ofFn x.1 ++ List.ofFn x.2) (List.ofFn y.1 ++ List.ofFn y.2) : ℝ) := by
    refine Fintype.sum_equiv (splitFinFun m n) _ _ fun x => ?_
    refine Fintype.sum_equiv (splitFinFun m n) _ _ fun y => ?_
    have hx : List.ofFn x = List.ofFn (splitFinFun m n x).1 ++ List.ofFn (splitFinFun m n x).2 := by
      have := ofFn_splitFinFun_symm m n (splitFinFun m n x).1 (splitFinFun m n x).2
      simpa using this
    have hy : List.ofFn y = List.ofFn (splitFinFun m n y).1 ++ List.ofFn (splitFinFun m n y).2 := by
      have := ofFn_splitFinFun_symm m n (splitFinFun m n y).1 (splitFinFun m n y).2
      simpa using this
    rw [hx, hy]
  have hsuper :
      ∑ x : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ y : (Fin m → Fin 4) × (Fin n → Fin 4),
        ((lcsLen (List.ofFn x.1) (List.ofFn y.1) : ℝ) +
          (lcsLen (List.ofFn x.2) (List.ofFn y.2) : ℝ)) ≤
      ∑ x : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ y : (Fin m → Fin 4) × (Fin n → Fin 4),
        (lcsLen (List.ofFn x.1 ++ List.ofFn x.2) (List.ofFn y.1 ++ List.ofFn y.2) : ℝ) := by
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    exact_mod_cast lcsLen_append_superadd (List.ofFn x.1) (List.ofFn x.2)
      (List.ofFn y.1) (List.ofFn y.2)
  have hsplit :
      ∑ x : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ y : (Fin m → Fin 4) × (Fin n → Fin 4),
        ((lcsLen (List.ofFn x.1) (List.ofFn y.1) : ℝ) +
          (lcsLen (List.ofFn x.2) (List.ofFn y.2) : ℝ)) =
      (4 : ℝ) ^ (2 * n) * (∑ x₁ : Fin m → Fin 4, ∑ y₁ : Fin m → Fin 4,
        (lcsLen (List.ofFn x₁) (List.ofFn y₁) : ℝ)) +
      (4 : ℝ) ^ (2 * m) * (∑ x₂ : Fin n → Fin 4, ∑ y₂ : Fin n → Fin 4,
        (lcsLen (List.ofFn x₂) (List.ofFn y₂) : ℝ)) := by
    simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    · have h1 :
          ∑ x₁ : Fin m → Fin 4, ∑ _x₂ : Fin n → Fin 4,
            ∑ y₁ : Fin m → Fin 4, ∑ _y₂ : Fin n → Fin 4,
              (lcsLen (List.ofFn x₁) (List.ofFn y₁) : ℝ) =
          ∑ x₁ : Fin m → Fin 4, (4 : ℝ) ^ n *
            (∑ y₁ : Fin m → Fin 4, (4 : ℝ) ^ n * (lcsLen (List.ofFn x₁) (List.ofFn y₁) : ℝ)) := by
        congr 1; ext x₁
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      rw [h1]
      simp only [← Finset.mul_sum]
      rw [two_mul, pow_add]
      ring
    · have h2 :
          ∑ _x₁ : Fin m → Fin 4, ∑ x₂ : Fin n → Fin 4,
            ∑ _y₁ : Fin m → Fin 4, ∑ y₂ : Fin n → Fin 4,
              (lcsLen (List.ofFn x₂) (List.ofFn y₂) : ℝ) =
          (4 : ℝ) ^ m * (∑ x₂ : Fin n → Fin 4, (4 : ℝ) ^ m *
            ∑ y₂ : Fin n → Fin 4, (lcsLen (List.ofFn x₂) (List.ofFn y₂) : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      rw [h2]
      simp only [← Finset.mul_sum]
      rw [two_mul, pow_add]
      ring
  have hpos_m : (0 : ℝ) < (4 : ℝ) ^ (2 * m) := by positivity
  have hpos_n : (0 : ℝ) < (4 : ℝ) ^ (2 * n) := by positivity
  have hpos_mn : (0 : ℝ) < (4 : ℝ) ^ (2 * (m + n)) := by positivity
  have hpow : (4 : ℝ) ^ (2 * (m + n)) = (4 : ℝ) ^ (2 * m) * (4 : ℝ) ^ (2 * n) := by
    rw [mul_add, pow_add]
  rw [hrewrite]
  calc
    ((4 : ℝ) ^ (2 * m))⁻¹ *
        (∑ x₁ : Fin m → Fin 4, ∑ y₁ : Fin m → Fin 4, (lcsLen (List.ofFn x₁) (List.ofFn y₁) : ℝ)) +
      ((4 : ℝ) ^ (2 * n))⁻¹ *
        (∑ x₂ : Fin n → Fin 4, ∑ y₂ : Fin n → Fin 4, (lcsLen (List.ofFn x₂) (List.ofFn y₂) : ℝ))
      = ((4 : ℝ) ^ (2 * (m + n)))⁻¹ *
          ((4 : ℝ) ^ (2 * n) * (∑ x₁ : Fin m → Fin 4, ∑ y₁ : Fin m → Fin 4,
            (lcsLen (List.ofFn x₁) (List.ofFn y₁) : ℝ)) +
          (4 : ℝ) ^ (2 * m) * (∑ x₂ : Fin n → Fin 4, ∑ y₂ : Fin n → Fin 4,
            (lcsLen (List.ofFn x₂) (List.ofFn y₂) : ℝ))) := by
        rw [hpow]
        field_simp [hpos_m.ne', hpos_n.ne']
    _ ≤ ((4 : ℝ) ^ (2 * (m + n)))⁻¹ *
        ∑ x : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ y : (Fin m → Fin 4) × (Fin n → Fin 4),
          (lcsLen (List.ofFn x.1 ++ List.ofFn x.2) (List.ofFn y.1 ++ List.ofFn y.2) : ℝ) := by
        rw [← hsplit]
        exact mul_le_mul_of_nonneg_left hsuper (inv_nonneg.mpr hpos_mn.le)

private lemma subadditive_neg_expectedLCS4 : Subadditive (fun n : ℕ => -expectedLCS4 n) := by
  intro m n
  linarith [expectedLCS4_superadd m n]

private lemma bddAbove_expectedLCS4_div :
    BddAbove ((fun n : ℕ => expectedLCS4 n / (n : ℝ)) '' Set.Ici 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (div_le_one hnpos).mpr (expectedLCS4_le_self n)

private lemma bddBelow_neg_expectedLCS4_div :
    BddBelow (range (fun n : ℕ => (-expectedLCS4 n) / (n : ℝ))) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst hn; simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    dsimp only
    rw [neg_div]
    have hle : expectedLCS4 n / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (expectedLCS4_le_self n)
    linarith

lemma expectedLCS4_div_le_chvatalSankoff4 {n : ℕ} (hn : 1 ≤ n) :
    expectedLCS4 n / (n : ℝ) ≤ chvatalSankoff4 :=
  le_csSup bddAbove_expectedLCS4_div ⟨n, hn, rfl⟩

/-- Fekete convergence of `expectedLCS4 n / n` to `chvatalSankoff4`. -/
theorem tendsto_chvatalSankoff4_aux :
    Tendsto (fun n : ℕ => expectedLCS4 n / (n : ℝ)) atTop (𝓝 chvatalSankoff4) := by
  have hsub := subadditive_neg_expectedLCS4
  have ht := hsub.tendsto_lim bddBelow_neg_expectedLCS4_div
  have hlim_eq : -hsub.lim = chvatalSankoff4 := by
    unfold chvatalSankoff4
    rw [Subadditive.lim, ← Real.sSup_neg]
    congr 1
    ext x
    simp only [Set.mem_neg, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨n, hn, hnx⟩
      exact ⟨n, hn, by rw [neg_div] at hnx; linarith⟩
    · rintro ⟨n, hn, hnx⟩
      exact ⟨n, hn, by rw [neg_div]; linarith⟩
  rw [← hlim_eq]
  have ht' := ht.neg
  refine ht'.congr fun n => ?_
  simp [neg_div]

lemma expectedLCS4_le_of_chvatalSankoff4_le {B : ℝ} (hB : chvatalSankoff4 ≤ B)
    (n : ℕ) (hn : 1 ≤ n) :
    expectedLCS4 n ≤ B * (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : expectedLCS4 n / (n : ℝ) ≤ B :=
    (expectedLCS4_div_le_chvatalSankoff4 hn).trans hB
  exact (div_le_iff₀ hnpos).mp hdiv

end ChvatalSankoff31b

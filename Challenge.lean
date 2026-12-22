module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Four-Letter Chvátal–Sankoff Constant (`constants/31b.md`): Formal Challenge

Defines the length `lcsLen u v` of a longest common subsequence of two four-letter strings
`u, v : List (Fin 4)` directly as the supremum of lengths of common `List.Sublist`s,
the expected LCS length `expectedLCS4 n` of two independent uniformly random four-letter
strings of length `n`, and the four-letter (DNA) Chvátal–Sankoff constant
`chvatalSankoff4 := sSup ((fun n => expectedLCS4 n / n) '' Set.Ici 1)`.

States three theorems:
1. `tendsto_chvatalSankoff4`: Fekete convergence `expectedLCS4 n / n → chvatalSankoff4`.
2. `chvatalSankoff4_le_83_120`: Asymptotic upper bound `chvatalSankoff4 ≤ 83 / 120` (`0.691666... < 0.708236`).
3. `expectedLCS4_le_83_120`: Uniform finite-`n` upper bound `expectedLCS4 n ≤ (83 / 120) * n` for all `n ≥ 1`.
-/

@[expose] public section

namespace ChvatalSankoff31b

open Finset BigOperators Filter
open scoped Topology

/-- Length of a longest common subsequence of `u` and `v` over the 4-letter alphabet `Fin 4`. -/
noncomputable def lcsLen (u v : List (Fin 4)) : ℕ :=
  sSup {k : ℕ | ∃ w : List (Fin 4), w.Sublist u ∧ w.Sublist v ∧ w.length = k}

/-- Expected length of a longest common subsequence of two independent uniformly random
four-letter strings of length `n`. -/
noncomputable def expectedLCS4 (n : ℕ) : ℝ :=
  ((4 : ℝ) ^ (2 * n))⁻¹ *
    ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)

/-- The four-letter Chvátal–Sankoff constant `C_{31b} = γ_4`. -/
noncomputable def chvatalSankoff4 : ℝ :=
  sSup ((fun n : ℕ => expectedLCS4 n / (n : ℝ)) '' Set.Ici 1)

/-- Fekete convergence of `expectedLCS4 n / n` to `chvatalSankoff4`. -/
theorem tendsto_chvatalSankoff4 :
    Tendsto (fun n : ℕ => expectedLCS4 n / (n : ℝ)) atTop (𝓝 chvatalSankoff4) := by
  sorry

/-- Certified upper bound `C_{31b} ≤ 83 / 120` (`0.691666... < 0.6917 < 0.708236`). -/
theorem chvatalSankoff4_le_83_120 : chvatalSankoff4 ≤ (83 : ℝ) / 120 := by
  sorry

/-- Uniform finite-`n` upper bound `E[LCS(X_n, Y_n)] ≤ (83 / 120) * n` for all `n ≥ 1`. -/
theorem expectedLCS4_le_83_120 (n : ℕ) (hn : 1 ≤ n) :
    expectedLCS4 n ≤ ((83 : ℝ) / 120) * (n : ℝ) := by
  sorry

end ChvatalSankoff31b

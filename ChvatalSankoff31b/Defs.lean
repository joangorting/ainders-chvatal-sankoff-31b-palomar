module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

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

end ChvatalSankoff31b

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import ChvatalSankoff31b.Defs
import ChvatalSankoff31b.Fekete
import ChvatalSankoff31b.CollatzWielandt
import ChvatalSankoff31b.CertCheck

/-!
# Solution: Machine-Checked Upper Bound `chvatalSankoff4 ≤ 83 / 120`

Proves the three target theorems of `Challenge.lean` without importing `Challenge.lean`.
-/

@[expose] public section

namespace ChvatalSankoff31b

open Filter
open scoped Topology

/-- Fekete convergence of `expectedLCS4 n / n` to `chvatalSankoff4`. -/
theorem tendsto_chvatalSankoff4 :
    Tendsto (fun n : ℕ => expectedLCS4 n / (n : ℝ)) atTop (𝓝 chvatalSankoff4) :=
  tendsto_chvatalSankoff4_aux

/-- Certified upper bound `C_{31b} ≤ 83 / 120` (`0.691666... < 0.6917 < 0.708236`). -/
theorem chvatalSankoff4_le_83_120 : chvatalSankoff4 ≤ (83 : ℝ) / 120 :=
  chvatalSankoff4_le_83_120_of_certSpec mainCertSpec

/-- Uniform finite-`n` upper bound `E[LCS(X_n, Y_n)] ≤ (83 / 120) * n` for all `n ≥ 1`. -/
theorem expectedLCS4_le_83_120 (n : ℕ) (hn : 1 ≤ n) :
    expectedLCS4 n ≤ ((83 : ℝ) / 120) * (n : ℝ) :=
  expectedLCS4_le_83_120_of_certSpec mainCertSpec n hn

end ChvatalSankoff31b

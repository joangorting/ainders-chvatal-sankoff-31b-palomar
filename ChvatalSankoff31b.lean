/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import ChvatalSankoff31b.Defs
public import ChvatalSankoff31b.LcsProps
public import ChvatalSankoff31b.Fekete
public import ChvatalSankoff31b.Automaton
public import ChvatalSankoff31b.Covering
public import ChvatalSankoff31b.CertCore
public import ChvatalSankoff31b.CollatzWielandt
public import ChvatalSankoff31b.CertCheck

@[expose] public section

namespace ChvatalSankoff31b

/-- Certified upper bound `C_{31b} ≤ 83 / 120` (`0.691666... < 0.6917 < 0.708236`). -/
theorem chvatalSankoff4_le_83_120_aux : chvatalSankoff4 ≤ (83 : ℝ) / 120 :=
  chvatalSankoff4_le_83_120_of_certSpec mainCertSpec

/-- Uniform finite-`n` upper bound `E[LCS(X_n, Y_n)] ≤ (83 / 120) * n` for all `n ≥ 1`. -/
theorem expectedLCS4_le_83_120_aux (n : ℕ) (hn : 1 ≤ n) :
    expectedLCS4 n ≤ ((83 : ℝ) / 120) * (n : ℝ) :=
  expectedLCS4_le_83_120_of_certSpec mainCertSpec n hn

end ChvatalSankoff31b

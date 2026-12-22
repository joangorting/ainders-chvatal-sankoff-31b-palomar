# Provenance and Attribution

This repository is an independently written Lean 4.36.0 and Mathlib v4.36.0
formalization by **Anders Houlberg** (ORCID `0009-0001-5943-3957`, Ainders Math
Lab, Copenhagen) proving the machine-checked upper bound

$$C_{31b} \le \frac{83}{120} = 0.691666\ldots < 0.708236$$

on the four-letter (DNA) Chvátal–Sankoff constant $C_{31b} = \gamma_4$
(`teorth/optimizationproblems`, `constants/31b.md`), together with Fekete
convergence and the uniform finite-$n$ bound $\mathbb{E}[\mathrm{LCS}(X_n, Y_n)] \le \frac{83}{120} n$
for all $n \ge 1$.

## Mathematical Lineage and Scope

No external source code, Lean files, or precomputed witness tables were copied
into this repository. Every Lean proof file and exact-integer certificate was
authored and synthesized independently (the untrusted Python certificate
synthesis script is external to this Lean verification package, as Lean's kernel
checks all 7,054 states, 44,090 transitions, and Collatz–Wielandt inequalities
directly from `mainTree` via `rfl`), building on the published and publicly
documented mathematical ideas below:

1. **V. Chvátal and D. Sankoff (1975)** (`[CS1975]`): *Longest common subsequences of two random sequences*, J. Appl. Probab. 12(2), 306–315. Introduced the Chvátal–Sankoff constants $\gamma_k$, Fekete's superadditive limit, and the initial upper bound $0.77291$ (as tabulated in `[D1994]`).
2. **V. Dančík (1994)** (`[D1994]`): *Expected length of longest common subsequences*, PhD thesis, University of Warwick. Established the standing unstarred published upper bound $C_{31b} \le 0.708236$ (Figure 4.6) via the transfer-matrix / automaton method.
3. **G. S. Lueker (2009)** (`[L2009]`): *Improved bounds on the average length of longest common subsequences*, J. ACM 56(3), 1–38, `doi:10.1145/1516512.1516519`. Formalized the finite-state automaton and Collatz–Wielandt spectral-radius framework for rigorous upper bounds on Chvátal–Sankoff constants.
4. **W. Kirschenman (2026)** (`[Kir2026]`, MIT): Introduced the single-step untruncated mask-closed canonical-backtrack automaton $S^{**}_{h_x, h_y}$ quotiented by $S_4$ symmetry (`willk30/optimization-certificates`, commit `ab5bedb47f8814abfc041291aa6f8dc27ed3b259`).
5. **Sonny (2026)** (`[Son2026h]`, MIT): Introduced the bisimulation-reduced, $0^h$-prefix-padded automaton $S^{**,\mathrm{red}}_{h_x, h_y}$ combining `[Kir2026]`'s $S^{**}$ construction with Zachary Frazier's (`[Fra2026]`) leading-1s dead-letter boundary quotient technique, $0^h$-prefix padding, and DOWN-phase mask absorption (`SonnyChecksIn/chvatal-sankoff-upper-bound-31b`, commit `462628e227dba4c6afdfe2eb8bdda51f5884a21a`). Our Lean 4.36.0 formalization adapts the $(h_x, h_y) = (4, 3)$ instance $S^{**,\mathrm{red}}_{4,3}$ ($7{,}054$ canonical states, $44{,}090$ transitions) with a direct covering invariant `Inv`, $S_4$-equivariant `(j, p)` hint-table replay, pure-rational power endgame (eliminating `Real.log`), and an independently synthesized positive integer Collatz–Wielandt witness verified entirely inside Lean's kernel.
6. **Prior related Lean 4 formalizations and background bounds:**
   - **A. V. Parmar (2026)** (`[Par2026]`, `avp1598/c31b-chvatal-sankoff-dna`, commit `4335cd7dc2c089043637484d4c07cb35d2cdd1a3`): Prior Lean 4 formalization of Fekete convergence for four-letter LCS and Lueker lower-bound reduction ($h = 2$ kernel-checked; $h = 10$ externally checked).
   - **A. V. Parmar (2026)** (`[Par2026b]`, `avp1598/c31b-kary-chvatal-sankoff`, commit `cd229c7cc1075ba4044fb31376f3059a05870fba`): Prior Lean 4 formalization of general-$k$ Fekete convergence, Lueker lower-bound reduction, and finite-matrix Collatz–Wielandt lemmas (with external $M_4/M_5$ upper-bound verifiers for $k = 5 \dots 15$).
   - **Z. Frazier (2026)** (`[Fra2026]`, `zfrzr/chvatal-sankoff`, commit `a5133e699ba73fed76d8d934a90968df6fb67a78`): Introduced the leading-1s dead-letter boundary quotient technique (adapted in `[Son2026h]`'s $S^{**,\mathrm{red}}$) and provides an independent Lean 4 formalization of balanced corner automaton lower bounds for LCS and the Chvátal–Sankoff constants (including a general $k$-letter soundness theorem). **A. V. Parmar (2026)** (`[Par2026c]`): Larger-width balanced corner automaton lower bounds.
   - **L. Jack (2026)** (`[J2026a]`), **N. Tiruviluamala (2026)** (`[Tir2026-31b]`/`-v2`/`-v3`), and **D. Wright (2026)** (`[NW2026-31b]`): Larger externally checked C++/Python upper bounds reaching $0.677442958670554^*$ using up to $626\text{M}$ states and/or KL-divergence redistribution.
   None of the above repositories' code or certificate data is copied here.

## AI Tooling Disclosure

This formalization was directed and reviewed by Anders Houlberg using:
- **Google Gemini (Antigravity CLI, Neon)** for primary Lean 4.36.0 proof engineering, certificate synthesis, and verification harness automation;
- **Anthropic Claude (`claude-opus-5-6`, Claude Code)** for early Phase-1 architectural consultation and separate-context pre-submission hostile audits (note: because `claude-opus-5-6` was also consulted during Phase-1 planning and Round 2 reviewed the Round 1 report, these audits are separate contexts rather than cross-family independent).

All proof terms are checked mechanically from scratch by Lean 4.36.0 (`lake --wfail build`, `leanchecker --fresh`), `nanoda_bin`, `con-ron --verified`, and local `lake comparator`, with zero `sorry` in `Solution`, zero `native_decide`, zero `Float`, zero `set_option` overrides, and strictly the three standard axioms `[propext, Classical.choice, Quot.sound]`.

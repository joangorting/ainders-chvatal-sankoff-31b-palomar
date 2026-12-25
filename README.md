# ChvatalSankoff31b: Machine-Checked Upper Bound `83 / 120` on `C_31b`

Self-contained, independently written Lean `v4.36.0` + Mathlib `v4.36.0` formalization (no external code or certificate data copied) proving an unconditional kernel-checked upper bound on the four-letter (DNA) Chvátal–Sankoff constant $C_{31b} = \gamma_4$ (`teorth/optimizationproblems`, `constants/31b.md`):

$$C_{31b} \le \frac{83}{120} = 0.691666\ldots < 0.708236.$$

This improves the 32-year-old standing unstarred published upper bound $0.708236$ of Dančík `[D1994]` by $0.01657$ and is verified completely inside Lean's kernel, with no external C++ or Python checker in the trust base (note that larger unrefereed externally-checked bounds in `constants/31b.md` reach $0.677442958670554^*$ using up to $626\text{M}$ states).

## Main Theorems (`Challenge.lean` / `Solution.lean`)

1. `ChvatalSankoff31b.tendsto_chvatalSankoff4`:
   $$\lim_{n \to \infty} \frac{\mathbb{E}[\mathrm{LCS}(X_n, Y_n)]}{n} = C_{31b}$$
   (Fekete convergence for two independent uniformly random four-letter strings of length $n$).
2. `ChvatalSankoff31b.chvatalSankoff4_le_83_120`:
   $$C_{31b} \le \frac{83}{120}.$$
3. `ChvatalSankoff31b.expectedLCS4_le_83_120`:
   $$\forall n \ge 1, \quad \mathbb{E}[\mathrm{LCS}(X_n, Y_n)] \le \frac{83}{120}\,n.$$

## Proof Architecture

- **`ChvatalSankoff31b/Defs.lean`**: Canonical definitions `lcsLen`, `expectedLCS4`, `chvatalSankoff4` (textually identical to `Challenge.lean`).
- **`ChvatalSankoff31b/LcsProps.lean`**: Exact snoc dynamic-programming recurrence for `lcsLen`, superadditivity, and $0^h$-prefix padding identities (`lcsLen_replicate_prefix_add`).
- **`ChvatalSankoff31b/Fekete.lean`**: Proves superadditivity of `expectedLCS4`, applies Mathlib's `Subadditive.tendsto_lim` to its negation, and identifies the resulting limit with the defining supremum (`tendsto_chvatalSankoff4_aux`, `expectedLCS4_le_of_chvatalSankoff4_le`).
- **`ChvatalSankoff31b/Automaton.lean`**: Exact integer transition system `stepRawSt` for the reduced single-step mask-closed automaton $S^{**,\mathrm{red}}_{4,3}$ (adapting `[Kir2026]`, `[Son2026h]`, and `[Fra2026]`'s leading-1s dead-letter boundary quotient), bit-packed state encoding `packSt`/`unpackSt`, and full $S_4$-equivariance (`stepRawSt_perm`).
- **`ChvatalSankoff31b/Covering.lean`**: Direct covering invariant `Inv` on $0^4$-padded strings, handling leading-1s dead-letter slots and DOWN-phase mask absorption directly to prove `exists_accepted_raw_path` for every pair $(X, Y)$ and every $1 \le \ell \le \mathrm{lcsLen}(X, Y)$.
- **`ChvatalSankoff31b/CertCore.lean`**: Balanced binary certificate tree `CertTree` (depth 13, 7,054 canonical states, 44,090 edges), kernel-reducible row/transition/Collatz–Wielandt checker `checkLeaf`/`checkRange` executing `stepRawSt` directly, and soundness theorem `certSpec_of_checkIdx`.
- **`ChvatalSankoff31b/CollatzWielandt.lean`**: $S_4$ lifting of raw walks onto the indexed hint table, deterministic prefix replay `replayCanon`, $k$-step Collatz–Wielandt path-sum induction (`cw_k_steps`), finite-prefix union bound (`tail_prob_le`), and pure-rational power endgame ($1756329^{83}\cdot 1000^{240} < 10000000^{83}\cdot 548^{240}$, avoiding `Real.log` and `Real.exp`).
- **`ChvatalSankoff31b/CertTable0..7.lean`, `CertTable.lean`, `CertShard00..31.lean`, `CertCheck.lean`**: Independently synthesized exact-integer certificate for $S^{**,\mathrm{red}}_{4,3}$ at $z = 137/1000$, $\lambda = 1756329/10^7$, $V_{\min} = 57{,}993$, $V_{\max} = 1{,}000{,}000$, verified across 32 shards (256 balanced `rfl` chunks) with zero `set_option` overrides. The untrusted Python certificate synthesis script is external to this verification package and outside the trust base.

## Trust & Verification Boundary

- Lean toolchain: `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`.
- Zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide` / `ofReduceBool` / `ofReduceNat`, zero `Float`, zero `unsafe` / `partial` / `implemented_by` / `extern`, zero `set_option` overrides, zero warnings under `lake --wfail build`.
- Strictly standard axioms only: `[propext, Classical.choice, Quot.sound]`.
- Independently checked across three distinct kernel implementations (`Lean 4.36.0` / `leanchecker --fresh` / local `lake comparator`, `nanoda_bin` on the full `solution.ndjson` export, and `con-ron --verified --jobs=2` on the exact same `solution.ndjson` export), plus external `Fidelity.lean` and 6/6 unconfounded adversarial negative controls. Note: `nanoda_bin` emits a known pretty-printer diagnostic `"Unable to print axioms"` with 0 typechecker errors; permitted axioms are enforced both by `unpermitted_axiom_hard_error: true` in `nanoda_bin` and independently by `#print axioms` + NDJSON axiom inspection.

## Building

```bash
# Optional: fetch prebuilt Mathlib oleans
lake exe cache get

# Full clean build and kernel replay
lake --wfail build ChvatalSankoff31b Solution
lake env leanchecker --fresh -v Solution
```

On Linux with `bubblewrap`, `lake comparator` can be run directly against `comparator.json`.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.

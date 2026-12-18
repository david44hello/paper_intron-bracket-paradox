# What to read

This guide summarizes the Lean 4 formalization of the mathematical results in *The Intron-Bracket Paradox: Contrasting Splice-Site Coupling Topologies in Evolutionary DNA Language Models and Splicing Predictors*.

## Scope of the formalization

The 20 mapped mathematical results of Section 2 of the paper are proved unconditionally in Lean 4 (v4.35.0) from Mathlib, depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There are no custom axioms, no external hypotheses, no cited-result inputs, and no computer-checked certificates.

1. **Perturbation estimands and partition invariance (`IntronBracket/Defs/Perturbation.lean`, `IntronBracket/Proofs/Perturbation.lean`):**
   - `eq_3_spatial_decomp`: exact additive nucleotide-level spatial decomposition `J(a, b) = ∑ t, Δ²ℓ_t` (Equation (3)).
   - `sec_2_2_norm_invariance`: exact cancellation of any positive common partition normalizing constant `Z_tot` in both `J(a, b)` and `Δℓ_s` (Section 2.2).
   - `cor_2_5_causal_vanishing`: for any causal single-nucleotide autoregressive model and site edits where the later edit is supported on positions `≥ b₀`, `Δ²ℓ_t = 0` for all `t < b₀` and `J(a, b)` equals the sum over `t ≥ b₀` (Corollary 2.5). This certifies exact pre-edit vanishing and the post-edit tail sum; the empirical attribution split between the acceptor dinucleotide and downstream coding codons is evaluated in Section 4.

2. **Theorem 2.1 — exact two-parse positivity, envelope bounds, and all four asymptotic regimes (`IntronBracket/Defs/TwoParse.lean`, `IntronBracket/Proofs/TwoParseCore.lean`, `IntronBracket/Proofs/RegimesAndExtensions.lean`):**
   - `thm_2_1_part1`: exact closed-form rational-log and `1 + fraction` identities and strict positivity `J_intron > 0` for all `α_d, α_a > 0` and `Δ_I ∈ ℝ` (Equation (4)).
   - `thm_2_1_part2_signed_error`: exact four-term signed error `J_intron - J_pw` for `α_d, α_a, Δ_I > 0` (Equation (5)).
   - `thm_2_1_part2_uniform_bound`: strict uniform bound `|J_intron - J_pw| < 2 ln 2` (hence `≤ 2 ln 2`).
   - `thm_2_1_part2_sharpness`: diagonal limit `J_intron(t, t, t) - J_pw(t, t, t) → -2 ln 2` and `|J_intron(t, t, t) - J_pw(t, t, t)| → 2 ln 2` as `t → ∞`.
   - `thm_2_1_part2_exp_decay`: explicit non-asymptotic exponential decay `|J_intron - J_pw| ≤ 2 exp(-η)` where `η = min(|α_d - Δ_I|, |α_a - Δ_I|, |α_d + α_a - Δ_I|, Δ_I)`.
   - `thm_2_1_part2_non_onesided`: explicit envelope sign-change witnesses (`J_pw(ln 2, ln 2, 2 ln 2) = 0 < ln(10/9) = J_intron(ln 2, ln 2, 2 ln 2)`, and `J_intron(ln 2, ln 2, ln 2) < J_pw(ln 2, ln 2, ln 2)`).
   - `thm_2_1_regimes_I_II`: for `0 < Δ_I < max(α_d, α_a)`, `J_pw = min(Δ_I, α_d, α_a)`, uniform arbitrary-path ratio bound `1 - R_intron α_d α_a Δ_I ≤ 2 exp(Δ_I - max(α_d, α_a))`, scaling limit `R_intron(β α_d, β α_a, β Δ_I) → 1`, and interior error limit `J_intron(β α_d, β α_a, β Δ_I) - β min(Δ_I, α_d, α_a) → 0` when `Δ_I ≠ min(α_d, α_a)`.
   - `thm_2_1_regime_III`: for `max(α_d, α_a) < Δ_I < α_d + α_a`, `J_pw = α_d + α_a - Δ_I`, interior error limit `→ 0`, and `R_intron(β α_d, β α_a, β Δ_I) → (α_d + α_a - Δ_I) / min(α_d, α_a) ∈ (0, 1)`.
   - `thm_2_1_regime_IV`: for fixed `α_d, α_a > 0`, `J_intron(α_d, α_a, Δ_I) - exp(-Δ_I)(exp(α_d) - 1)(exp(α_a) - 1) = O(exp(-2 Δ_I))`, `J_intron → 0`, and `R_intron → 0` as `Δ_I → ∞`.

3. **Remark 2.2 and Corollary 2.3 — ablation-dependent parses, ratio bounds, and cryptic dilution (`IntronBracket/Proofs/RegimesAndExtensions.lean`):**
   - `rem_2_2_ablation_dep_det`: exact determinant `c(x - u)(y - v)` and sign equivalences for `J_ablationDep > 0` and `J_ablationDep < 0`.
   - `rem_2_2_R_gt_one_witness`: explicit relative weights `(1.1, 0.4, 0.4, 0.91)` at `x = y = c = 0.1, u = v = 3`, strictly deleterious single edits, `R > 1`, and certified four-decimal rounding interval `1.81255 < R < 1.81265` (`R ≈ 1.8126`).
   - `cor_2_3_ratio_bounds`: strictly deleterious single ablations (`Δℓ_d < 0`, `Δℓ_a < 0`) and `0 < R_intron < 1` in the ablation-invariant two-parse model.
   - `cor_2_3_cryptic_det`: exact four-weight determinant `(1 - x)(1 - y)(c_0 - c_d c_a)` and positivity equivalence `J_cryptic > 0 ↔ c_0 > c_d c_a` (Equation (6)).
   - `cor_2_3_cryptic_witness`: explicit witness `c_d = c_a = 0.2 > c_0 = 0.05` giving `c_0 - c_d c_a = 0.01 > 0` and `J_cryptic > 0`.

4. **Proposition 2.4 — exon-decoupling bound and 3-periodic coding-information barrier (`IntronBracket/Proofs/ExonBarrier.lean`):**
   - `prop_2_4_exon_bound`: exact determinant `s(1 - x)(1 - y)` (zero `O(s²)` remainder) and exponential bound `0 < J_exon ≤ s / ((x + c₁)(y + c₂)) ≤ exp(α_a1 + α_d2 - Δ_exon)` (Equation (7)).
   - `prop_2_4_coding_barrier`: exact expected exon-skipping deficit under the independent-site (0th-order) 3-periodic finite-alphabet coding emission model with normalized nonnegative coding distributions (`P_coding φ a ≥ 0`, `∑ a, P_coding φ a = 1`, allowing zero-probability coding emissions) and strictly positive intron emission (`P_intron a > 0`) (Equation (8)). The parenthetical remark on dependent-emission conditional KL divergence in Proposition 2.4 is outside the formalization.
   - `prop_2_4_kl_nonneg`: Gibbs nonnegativity `0 ≤ D_KL(P ‖ Q)` for finite probability distributions with `Q > 0`.

## Outside the formalization

Four sections of the paper are empirical, computational, or forward-looking and are recorded as `NOT COUNTED` in [CLAIM_MAP.tsv](CLAIM_MAP.tsv):
- Hypothesis 2.6 (empirical hypothesis on DNA language models and splicing predictors),
- Section 2.3 (numerical 43-state Bayesian gene HMM sufficiency experiment),
- Sections 3–4 (multi-species genomic and clinical benchmark evaluations across Cohorts A–D, Tables 1–3, and Figures 1–5),
- Section 5 (Open Question 5.1 and Conjecture 5.2).

## Notes on proof routes

- In `thm_2_1_regimes_I_II`, the uniform arbitrary-path bound `1 - R_intron α_d α_a Δ_I ≤ 2 exp(Δ_I - max(α_d, α_a))` compares the log gap directly against the smaller single-site loss so the factor `1 - y` cancels without needing a lower cutoff on the smaller penalty.
- In `thm_2_1_regime_IV`, the `O(exp(-2 Δ_I))` expansion is proved directly from the elementary two-sided logarithm estimate `z - z² ≤ log(1 + z) ≤ z` for `z ≥ 0`.
- In `rem_2_2_R_gt_one_witness`, the four-decimal rounding interval `1.81255 < log(1001/160) / log(11/4) < 1.81265` is certified cleanly by comparing `16 log(1001/160)` and `29 log(11/4)` via rational inequalities on `log((1001/160)^16 / (11/4)^29)`.

## File map

- [IntronBracket.lean](IntronBracket.lean): root library module importing `IntronBracket.Paper.Statements`.
- [IntronBracket/Defs/Perturbation.lean](IntronBracket/Defs/Perturbation.lean): coupling, ratio, spatial attribution, and causal autoregressive definitions.
- [IntronBracket/Defs/TwoParse.lean](IntronBracket/Defs/TwoParse.lean): two-parse, ablation-dependent, cryptic, exon-decoupling, and 3-periodic emission definitions.
- [IntronBracket/Paper/Statements.lean](IntronBracket/Paper/Statements.lean): all 20 mapped theorem statements linking to the proof modules.
- [IntronBracket/Proofs/](IntronBracket/Proofs/): four proof modules (`Perturbation.lean`, `TwoParseCore.lean`, `RegimesAndExtensions.lean`, `ExonBarrier.lean`).
- [PrintAxioms.lean](PrintAxioms.lean): standalone `#check` and `#print axioms` probe for all 20 theorems.
- [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT.md](AUDIT.md): paper-to-Lean claim map and machine-generated kernel axiom audit.
- [../comparator/](../comparator/): `Challenge.lean`, `comparator.json`, and `lakefile.toml` for `lake comparator`.

## How the release was checked

Run `bash scripts/check.sh` in `lean/` to verify the frozen statement hashes, scan all Lean sources for forbidden constructs, build all modules, and check `AUDIT.md` against Lean's `#print axioms` output. Independent verification also runs `lake env lean PrintAxioms.lean`, whole-tree kernel replay, independent export checkers (`leanchecker` default and paranoid, `lean4lean`, `con-leche`, `con-ron`, bundled NanoDa, and standalone NanoDa 0.4.32), and `lake comparator` in standard and `--paranoid` modes (including standalone NanoDa 0.4.32).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

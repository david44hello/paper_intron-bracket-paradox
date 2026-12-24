<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_intron-bracket-paradox/
<!-- LIVE-LINKS-END -->

# Lean proofs: the intron-bracket paradox

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_intron-bracket-paradox).

We prove the 20 mapped mathematical results of Section 2 of the paper unconditionally in Lean 4 from Mathlib, with no custom assumptions or external hypotheses:

- **Theorem 2.1**: exact two-parse intron-bracket positivity (Equation (4)), exact four-term signed error relative to the piecewise-linear envelope `J_pw` (Equation (5)), strict uniform error bound `< 2 ln 2` and diagonal sharpness, explicit exponential decay `≤ 2 exp(-η)`, non-one-sidedness witnesses, and all four asymptotic regimes (Regimes I–IV).
- **Remark 2.2**: exact determinant `c(x - u)(y - v)` and sign criterion for ablation-dependent alternative parses, together with the explicit two-parse witness achieving `R_intron ∈ (1.81255, 1.81265)` (certifying `R_intron ≈ 1.8126 > 1`).
- **Corollary 2.3**: deleterious single ablations and strict ratio bounds `0 < R_intron < 1` in the ablation-invariant two-parse model, plus the four-weight cryptic determinant `(1 - x)(1 - y)(c_0 - c_d c_a)` (Equation (6)), positivity criterion `c_0 > c_d c_a`, and explicit cryptic witness.
- **Proposition 2.4**: exact factorized-boundary exon determinant `s(1 - x)(1 - y)` and exponential decoupling bound `0 < J_exon ≤ s / ((x + c₁)(y + c₂)) ≤ exp(α_a1 + α_d2 - Δ_exon)` (Equation (7)), exact expected exon-skipping deficit under a 0th-order 3-periodic emission model (Equation (8)), and nonnegativity of per-phase KL divergence.
- **Corollary 2.5 and Section 2.1–2.2**: exact additive nucleotide-level spatial decomposition (Equation (3)), partition normalizing-constant invariance, and causal vanishing `Δ²ℓ_t = 0` strictly before the later edit for any causal single-nucleotide autoregressive model.

What is proved, what is outside the formalization, and how the release was checked: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 20 distinct declarations across 20 mapped rows (4 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

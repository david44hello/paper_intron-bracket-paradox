-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import IntronBracket.Defs.Perturbation
public import IntronBracket.Defs.TwoParse
public import IntronBracket.Proofs.Perturbation
public import IntronBracket.Proofs.TwoParseCore
public import IntronBracket.Proofs.ExonBarrier
public import IntronBracket.Proofs.RegimesAndExtensions

/-!
# Formalized mathematical results

This file collects the statements of all theorems, remarks, corollaries, and propositions from
Section 2 of the paper. Every statement is proved unconditionally from Mathlib without external
hypotheses or custom assumptions.
-/

@[expose] public section

namespace IntronBracket

open Filter Topology Asymptotics

/-! ## Section 2.1–2.2: Perturbation estimands and partition invariance -/

/-- Equation (3): exact additive nucleotide-level spatial decomposition
`J(a, b) = ∑ t, Δ²ℓ_t` for any sequence length `T` and per-position log-likelihoods `ℓ_t`. -/
theorem eq_3_spatial_decomp {α : Type*} {T : ℕ}
    (ℓ : Fin T → (Fin T → α) → ℝ) (S_WT S_a S_b S_ab : Fin T → α) :
    secondOrderCoupling (totalLogLik ℓ S_WT) (totalLogLik ℓ S_a)
        (totalLogLik ℓ S_b) (totalLogLik ℓ S_ab) =
      ∑ t : Fin T, spatialAttribution ℓ S_WT S_a S_b S_ab t :=
  eq_3_spatial_decomp_proof ℓ S_WT S_a S_b S_ab

/-- Section 2.2: invariance of second-order couplings `J` and single-site log-ratios `Δℓ_s`
under division by any positive common partition normalizing constant `Z_tot`. -/
theorem sec_2_2_norm_invariance {Z_WT Z_a Z_b Z_ab Z_tot : ℝ}
    (hWT : 0 < Z_WT) (ha : 0 < Z_a) (hb : 0 < Z_b) (hab : 0 < Z_ab) (htot : 0 < Z_tot) :
    couplingFromWeights (Z_WT / Z_tot) (Z_a / Z_tot) (Z_b / Z_tot) (Z_ab / Z_tot) =
        couplingFromWeights Z_WT Z_a Z_b Z_ab ∧
      singleShift (Real.log (Z_WT / Z_tot)) (Real.log (Z_a / Z_tot)) =
        singleShift (Real.log Z_WT) (Real.log Z_a) :=
  sec_2_2_norm_invariance_proof hWT ha hb hab htot

/-! ## Theorem 2.1: Exact two-parse intron-bracket positivity and asymptotic regimes -/

/-- Theorem 2.1(1), Equation (4): exact closed-form two-parse coupling identity and strict
positivity for all `α_d, α_a > 0` and all `Δ_I ∈ ℝ`. -/
theorem thm_2_1_part1 {α_d α_a Δ_I : ℝ} (hd : 0 < α_d) (ha : 0 < α_a) :
    J_intron α_d α_a Δ_I =
        Real.log (((Real.exp (-α_d) * Real.exp (-α_a) + Real.exp (-Δ_I)) *
          (1 + Real.exp (-Δ_I))) /
          ((Real.exp (-α_d) + Real.exp (-Δ_I)) *
          (Real.exp (-α_a) + Real.exp (-Δ_I)))) ∧
      J_intron α_d α_a Δ_I =
        Real.log (1 + (Real.exp (-Δ_I) * (1 - Real.exp (-α_d)) * (1 - Real.exp (-α_a))) /
          ((Real.exp (-α_d) + Real.exp (-Δ_I)) *
          (Real.exp (-α_a) + Real.exp (-Δ_I)))) ∧
      0 < J_intron α_d α_a Δ_I :=
  thm_2_1_part1_proof hd ha

/-- Theorem 2.1(2), Equation (5): exact signed error formula between `J_intron` and the
piecewise-linear asymptotic envelope `J_pw` for `α_d, α_a, Δ_I > 0`. -/
theorem thm_2_1_part2_signed_error {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) :
    J_intron α_d α_a Δ_I - J_pw α_d α_a Δ_I =
      Real.log (1 + Real.exp (-|α_d + α_a - Δ_I|)) +
        Real.log (1 + Real.exp (-Δ_I)) -
        Real.log (1 + Real.exp (-|α_d - Δ_I|)) -
        Real.log (1 + Real.exp (-|α_a - Δ_I|)) :=
  thm_2_1_part2_signed_error_proof hd ha hΔ

/-- Theorem 2.1(2): uniform strict bound `|J_intron - J_pw| < 2 ln 2` (and hence `≤ 2 ln 2`)
for all `α_d, α_a, Δ_I > 0`. -/
theorem thm_2_1_part2_uniform_bound {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) :
    |J_intron α_d α_a Δ_I - J_pw α_d α_a Δ_I| < 2 * Real.log 2 :=
  thm_2_1_part2_uniform_bound_proof hd ha hΔ

/-- Theorem 2.1(2): sharpness of the `2 ln 2` bound along the diagonal
`α_d = α_a = Δ_I = t → ∞`. -/
theorem thm_2_1_part2_sharpness :
    Tendsto (fun t : ℝ => J_intron t t t - J_pw t t t) atTop (nhds (-(2 * Real.log 2))) ∧
      Tendsto (fun t : ℝ => |J_intron t t t - J_pw t t t|) atTop (nhds (2 * Real.log 2)) :=
  thm_2_1_part2_sharpness_proof

/-- Theorem 2.1(2): explicit exponential decay `|J_intron - J_pw| ≤ 2 exp(-η)` away from
regime boundary crossings, where `η = boundaryMargin α_d α_a Δ_I`. -/
theorem thm_2_1_part2_exp_decay {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) :
    |J_intron α_d α_a Δ_I - J_pw α_d α_a Δ_I| ≤
      2 * Real.exp (-boundaryMargin α_d α_a Δ_I) :=
  thm_2_1_part2_exp_decay_proof hd ha hΔ

/-- Theorem 2.1(2): non-one-sidedness of `J_pw` as an envelope: at `α_d = α_a = ln 2` and
`Δ_I = 2 ln 2`, `J_pw = 0` while `J_intron = ln(10/9) > 0`; at `α_d = α_a = Δ_I = ln 2`,
`J_intron < J_pw`. -/
theorem thm_2_1_part2_non_onesided :
    J_pw (Real.log 2) (Real.log 2) (2 * Real.log 2) = 0 ∧
      J_intron (Real.log 2) (Real.log 2) (2 * Real.log 2) = Real.log (10 / 9) ∧
      0 < J_intron (Real.log 2) (Real.log 2) (2 * Real.log 2) ∧
      J_intron (Real.log 2) (Real.log 2) (Real.log 2) <
        J_pw (Real.log 2) (Real.log 2) (Real.log 2) :=
  thm_2_1_part2_non_onesided_proof

/-- Theorem 2.1(2), Regimes I–II (`0 < Δ_I < max(α_d, α_a)`): `J_pw = min(Δ_I, α_d, α_a)`,
uniform arbitrary-path bound `1 - R_intron α_d α_a Δ_I ≤ 2 exp(Δ_I - max(α_d, α_a))`,
under scaling `β → ∞` we have `R_intron(β α_d, β α_a, β Δ_I) → 1`, and away from the
Regime I/II boundary (`Δ_I ≠ min(α_d, α_a)`) the approximation error
`J_intron(β α_d, β α_a, β Δ_I) - β min(Δ_I, α_d, α_a) → 0`. -/
theorem thm_2_1_regimes_I_II {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) (hlt : Δ_I < max α_d α_a) :
    J_pw α_d α_a Δ_I = min Δ_I (min α_d α_a) ∧
      1 - R_intron α_d α_a Δ_I ≤ 2 * Real.exp (Δ_I - max α_d α_a) ∧
      Tendsto (fun β : ℝ => R_intron (β * α_d) (β * α_a) (β * Δ_I)) atTop (nhds 1) ∧
      (Δ_I ≠ min α_d α_a →
        Tendsto (fun β : ℝ => J_intron (β * α_d) (β * α_a) (β * Δ_I) -
          β * min Δ_I (min α_d α_a)) atTop (nhds 0)) :=
  thm_2_1_regimes_I_II_proof hd ha hΔ hlt

/-- Theorem 2.1(2), Regime III (`max(α_d, α_a) < Δ_I < α_d + α_a`): `J_pw = α_d + α_a - Δ_I`,
under scaling `β → ∞` the error `J_intron(β α_d, β α_a, β Δ_I) - β(α_d + α_a - Δ_I) → 0`,
and `R_intron(β α_d, β α_a, β Δ_I) → (α_d + α_a - Δ_I) / min(α_d, α_a) ∈ (0, 1)`. -/
theorem thm_2_1_regime_III {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hgt : max α_d α_a < Δ_I) (hlt : Δ_I < α_d + α_a) :
    J_pw α_d α_a Δ_I = α_d + α_a - Δ_I ∧
      0 < (α_d + α_a - Δ_I) / min α_d α_a ∧
      (α_d + α_a - Δ_I) / min α_d α_a < 1 ∧
      Tendsto (fun β : ℝ => J_intron (β * α_d) (β * α_a) (β * Δ_I) -
        β * (α_d + α_a - Δ_I)) atTop (nhds 0) ∧
      Tendsto (fun β : ℝ => R_intron (β * α_d) (β * α_a) (β * Δ_I))
        atTop (nhds ((α_d + α_a - Δ_I) / min α_d α_a)) :=
  thm_2_1_regime_III_proof hd ha hgt hlt

/-- Theorem 2.1(2), Deep Regime IV (`Δ_I → ∞` at fixed `α_d, α_a > 0`):
`J_intron = exp(-Δ_I)(exp(α_d) - 1)(exp(α_a) - 1) + O(exp(-2 Δ_I))`, `J_intron → 0`,
and `R_intron → 0`. -/
theorem thm_2_1_regime_IV {α_d α_a : ℝ} (hd : 0 < α_d) (ha : 0 < α_a) :
    (fun Δ_I : ℝ => J_intron α_d α_a Δ_I -
        Real.exp (-Δ_I) * (Real.exp α_d - 1) * (Real.exp α_a - 1)) =O[atTop]
      (fun Δ_I : ℝ => Real.exp (-(2 * Δ_I))) ∧
      Tendsto (fun Δ_I : ℝ => J_intron α_d α_a Δ_I) atTop (nhds 0) ∧
      Tendsto (fun Δ_I : ℝ => R_intron α_d α_a Δ_I) atTop (nhds 0) :=
  thm_2_1_regime_IV_proof hd ha

/-! ## Remark 2.2: Ablation-dependent alternative emission -/

/-- Remark 2.2: exact determinant `Z_da Z_WT - Z_d Z_a = c (x - u) (y - v)` and sign
characterization for the ablation-dependent two-parse model. -/
theorem rem_2_2_ablation_dep_det {x y c u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    (x * y + c * u * v) * (1 + c) - (x + c * u) * (y + c * v) = c * (x - u) * (y - v) ∧
      (0 < J_ablationDep x y c u v ↔ 0 < (x - u) * (y - v)) ∧
      (J_ablationDep x y c u v < 0 ↔ (x - u) * (y - v) < 0) :=
  rem_2_2_ablation_dep_det_proof hx hy hc hu hv

/-- Remark 2.2: explicit two-parse witness (`x = y = c = 0.1`, `u = v = 3`) with relative
weights `(1.1, 0.4, 0.4, 0.91)`, deleterious single edits, and
`R_intron ∈ (1.81255, 1.81265)` (certifying 4-decimal rounding `1.8126` and `R_intron > 1`). -/
theorem rem_2_2_R_gt_one_witness :
    (1 + (1 / 10 : ℝ) = 11 / 10) ∧
      ((1 / 10 : ℝ) + (1 / 10) * 3 = 4 / 10) ∧
      ((1 / 10 : ℝ) * (1 / 10) + (1 / 10) * 3 * 3 = 91 / 100) ∧
      singleShift (Real.log (1 + (1 / 10 : ℝ))) (Real.log ((1 / 10 : ℝ) + (1 / 10) * 3)) < 0 ∧
      1 < R_ablationDep (1 / 10) (1 / 10) (1 / 10) 3 3 ∧
      (181255 / 100000 : ℝ) < R_ablationDep (1 / 10) (1 / 10) (1 / 10) 3 3 ∧
      R_ablationDep (1 / 10) (1 / 10) (1 / 10) 3 3 < (181265 / 100000 : ℝ) :=
  rem_2_2_R_gt_one_witness_proof

/-! ## Corollary 2.3: Two-parse ratio bound and four-weight cryptic determinant -/

/-- Corollary 2.3: under the ablation-invariant two-parse model (`α_d, α_a > 0`, `Δ_I ∈ ℝ`),
both single ablations are strictly deleterious (`Δℓ_d < 0`, `Δℓ_a < 0`) and `0 < R_intron < 1`. -/
theorem cor_2_3_ratio_bounds {α_d α_a Δ_I : ℝ} (hd : 0 < α_d) (ha : 0 < α_a) :
    singleShift (Real.log (1 + Real.exp (-Δ_I)))
        (Real.log (Real.exp (-α_d) + Real.exp (-Δ_I))) < 0 ∧
      singleShift (Real.log (1 + Real.exp (-Δ_I)))
        (Real.log (Real.exp (-α_a) + Real.exp (-Δ_I))) < 0 ∧
      0 < R_intron α_d α_a Δ_I ∧
      R_intron α_d α_a Δ_I < 1 :=
  cor_2_3_ratio_bounds_proof hd ha

/-- Corollary 2.3, Equation (6): exact determinant `(1 - x)(1 - y)(c_0 - c_d c_a)` and
necessary-and-sufficient positivity criterion `J_cryptic > 0 ↔ c_0 > c_d c_a`. -/
theorem cor_2_3_cryptic_det {x y c_d c_a c_0 : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hcd : 0 ≤ c_d) (hca : 0 ≤ c_a) (hc0 : 0 ≤ c_0) :
    (x * y + c_d * y + c_a * x + c_0) * (1 + c_d + c_a + c_0) -
        (x + c_d + c_a * x + c_0) * (y + c_d * y + c_a + c_0) =
      (1 - x) * (1 - y) * (c_0 - c_d * c_a) ∧
      (0 < J_cryptic x y c_d c_a c_0 ↔ c_d * c_a < c_0) :=
  cor_2_3_cryptic_det_proof hx0 hx1 hy0 hy1 hcd hca hc0

/-- Corollary 2.3: witness that individual cryptic weights may exceed `c_0` while maintaining
positive coupling (`c_d = c_a = 0.2 > c_0 = 0.05` gives `c_0 - c_d c_a = 0.01 > 0`). -/
theorem cor_2_3_cryptic_witness {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    (1 / 20 : ℝ) < 1 / 5 ∧
      (1 / 20 : ℝ) - (1 / 5) * (1 / 5) = 1 / 100 ∧
      0 < J_cryptic x y (1 / 5) (1 / 5) (1 / 20) :=
  cor_2_3_cryptic_witness_proof hx0 hx1 hy0 hy1

/-! ## Proposition 2.4: Parameterized exon-decoupling bound and coding barrier -/

/-- Proposition 2.4, Equation (7): exact determinant `s (1 - x) (1 - y)` (zero `O(s²)`
remainder) and exponential exon-decoupling bound
`0 < J_exon ≤ s / ((x + c₁)(y + c₂)) ≤ exp(α_a1 + α_d2 - Δ_exon)`. -/
theorem prop_2_4_exon_bound {α_a1 α_d2 c₁ c₂ Δ_exon : ℝ}
    (ha1 : 0 < α_a1) (hd2 : 0 < α_d2) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) :
    ((Real.exp (-α_a1) + c₁) * (Real.exp (-α_d2) + c₂) + Real.exp (-Δ_exon)) *
          ((1 + c₁) * (1 + c₂) + Real.exp (-Δ_exon)) -
        ((Real.exp (-α_a1) + c₁) * (1 + c₂) + Real.exp (-Δ_exon)) *
          ((1 + c₁) * (Real.exp (-α_d2) + c₂) + Real.exp (-Δ_exon)) =
        Real.exp (-Δ_exon) * (1 - Real.exp (-α_a1)) * (1 - Real.exp (-α_d2)) ∧
      0 < J_exon α_a1 α_d2 c₁ c₂ Δ_exon ∧
      J_exon α_a1 α_d2 c₁ c₂ Δ_exon ≤
        Real.exp (-Δ_exon) / ((Real.exp (-α_a1) + c₁) * (Real.exp (-α_d2) + c₂)) ∧
      Real.exp (-Δ_exon) / ((Real.exp (-α_a1) + c₁) * (Real.exp (-α_d2) + c₂)) ≤
        Real.exp (α_a1 + α_d2 - Δ_exon) :=
  prop_2_4_exon_bound_proof ha1 hd2 hc1 hc2

/-- Proposition 2.4, Equation (8): under an independent-site (0th-order) 3-periodic coding
emission model starting at frame phase `φ₀`, the expected exon-skipping log-likelihood deficit
equals the sum of per-phase KL divergences across the exon plus the reading-frame and prior
terms. -/
theorem prop_2_4_coding_barrier {α : Type*} [Fintype α] {L : ℕ}
    (P_coding : Fin 3 → α → ℝ) (P_intron : α → ℝ) (φ₀ : Fin 3)
    (Δ_frame : Fin 3 → ℝ) (Δ_prior : ℝ)
    (hP_nonneg : ∀ φ a, 0 ≤ P_coding φ a)
    (hP_sum : ∀ φ, ∑ a : α, P_coding φ a = 1)
    (hQ_pos : ∀ a, 0 < P_intron a) :
    expectedExonSkipDeficit L P_coding P_intron φ₀ Δ_frame Δ_prior =
      (∑ j : Fin L, klDiv (P_coding (phaseAt φ₀ j.val)) P_intron) +
        Δ_frame ⟨L % 3, Nat.mod_lt L (Nat.succ_pos 2)⟩ + Δ_prior :=
  prop_2_4_coding_barrier_proof P_coding P_intron φ₀ Δ_frame Δ_prior hP_nonneg hP_sum hQ_pos

/-- Proposition 2.4 (Gibbs inequality): every per-site KL divergence `D_KL(P ‖ Q)` in
Equation (8) is nonnegative whenever `P` and `Q` are discrete probability distributions with
strictly positive `Q`. -/
theorem prop_2_4_kl_nonneg {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP_nonneg : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hQ_pos : ∀ a, 0 < Q a) (hQ_sum : ∑ a : α, Q a = 1) :
    0 ≤ klDiv P Q :=
  prop_2_4_kl_nonneg_proof P Q hP_nonneg hP_sum hQ_pos hQ_sum

/-! ## Corollary 2.5: Causal vanishing before the later edit -/

/-- Corollary 2.5: for any causal single-nucleotide autoregressive model and two site edits
where the later edit `siteB` only modifies positions `≥ b₀`, the per-position attribution
`Δ²ℓ_t` vanishes identically for all `t < b₀`, and the total coupling equals the sum over
positions `t ≥ b₀`. -/
theorem cor_2_5_causal_vanishing {α : Type*} {T : ℕ}
    (ℓ : Fin T → (Fin T → α) → ℝ) (h_causal : IsCausalAR ℓ)
    (siteA siteB : Fin T → Prop) [DecidablePred siteA] [DecidablePred siteB]
    (altA altB S_WT : Fin T → α) (b₀ : Fin T)
    (h_later : ∀ i : Fin T, siteB i → b₀ ≤ i) :
    (∀ t : Fin T, t < b₀ →
        spatialAttribution ℓ S_WT (applyEdit siteA altA S_WT)
          (applyEdit siteB altB S_WT)
          (applyEdit siteB altB (applyEdit siteA altA S_WT)) t = 0) ∧
      secondOrderCoupling
          (totalLogLik ℓ S_WT)
          (totalLogLik ℓ (applyEdit siteA altA S_WT))
          (totalLogLik ℓ (applyEdit siteB altB S_WT))
          (totalLogLik ℓ (applyEdit siteB altB (applyEdit siteA altA S_WT))) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => b₀ ≤ t),
          spatialAttribution ℓ S_WT (applyEdit siteA altA S_WT)
            (applyEdit siteB altB S_WT)
            (applyEdit siteB altB (applyEdit siteA altA S_WT)) t :=
  cor_2_5_causal_vanishing_proof ℓ h_causal siteA siteB altA altB S_WT b₀ h_later

end IntronBracket

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Perturbation estimands and causal autoregressive sequence models

This file defines the second-order epistatic log-likelihood coupling `J`, the single-site
log-likelihood shift `Δℓ`, the normalized epistasis ratio `R`, the nucleotide-level additive
spatial decomposition `Δ²ℓ_t`, and causal single-nucleotide autoregressive models.
-/

@[expose] public section

namespace IntronBracket

/-- Second-order epistatic log-likelihood coupling
`J(a, b) = ℓ(S_ab) - ℓ(S_a) - ℓ(S_b) + ℓ(S_WT)`. -/
noncomputable def secondOrderCoupling (ℓ_WT ℓ_a ℓ_b ℓ_ab : ℝ) : ℝ :=
  ℓ_ab - ℓ_a - ℓ_b + ℓ_WT

/-- Single-site log-likelihood shift `Δℓ_s = ℓ(S_s) - ℓ(S_WT)`. -/
noncomputable def singleShift (ℓ_WT ℓ_s : ℝ) : ℝ :=
  ℓ_s - ℓ_WT

/-- Normalized epistasis ratio `R(a, b) = J(a, b) / min(-Δℓ_a, -Δℓ_b)`. -/
noncomputable def epistasisRatio (ℓ_WT ℓ_a ℓ_b ℓ_ab : ℝ) : ℝ :=
  secondOrderCoupling ℓ_WT ℓ_a ℓ_b ℓ_ab /
    min (-singleShift ℓ_WT ℓ_a) (-singleShift ℓ_WT ℓ_b)

/-- Second-order coupling evaluated from unnormalized relative partition weights `Z`
via `ℓ = log Z`. -/
noncomputable def couplingFromWeights (Z_WT Z_a Z_b Z_ab : ℝ) : ℝ :=
  secondOrderCoupling (Real.log Z_WT) (Real.log Z_a) (Real.log Z_b) (Real.log Z_ab)

/-- Normalized epistasis ratio evaluated from unnormalized relative partition weights `Z`. -/
noncomputable def ratioFromWeights (Z_WT Z_a Z_b Z_ab : ℝ) : ℝ :=
  epistasisRatio (Real.log Z_WT) (Real.log Z_a) (Real.log Z_b) (Real.log Z_ab)

/-- Total sequence log-likelihood `ℓ(S) = ∑ t, ℓ_t(S)` for a sequence of length `T`. -/
noncomputable def totalLogLik {α : Type*} {T : ℕ} (ℓ : Fin T → (Fin T → α) → ℝ) (S : Fin T → α) : ℝ :=
  ∑ t : Fin T, ℓ t S

/-- Per-nucleotide second-order attribution `Δ²ℓ_t = ℓ_t(S_ab) - ℓ_t(S_a) - ℓ_t(S_b) + ℓ_t(S_WT)`. -/
noncomputable def spatialAttribution {α : Type*} {T : ℕ} (ℓ : Fin T → (Fin T → α) → ℝ)
    (S_WT S_a S_b S_ab : Fin T → α) (t : Fin T) : ℝ :=
  secondOrderCoupling (ℓ t S_WT) (ℓ t S_a) (ℓ t S_b) (ℓ t S_ab)

/-- Causal single-nucleotide autoregressive property: at each position `t`, the conditional
log-likelihood `ℓ_t(S)` depends only on the prefix `(S_0, ..., S_t)`. -/
def IsCausalAR {α : Type*} {T : ℕ} (ℓ : Fin T → (Fin T → α) → ℝ) : Prop :=
  ∀ (t : Fin T) (S₁ S₂ : Fin T → α), (∀ i : Fin T, i ≤ t → S₁ i = S₂ i) → ℓ t S₁ = ℓ t S₂

/-- Apply a site edit supported on `site : Fin T → Prop`, substituting `alt i` where `site i`
holds and keeping `S i` elsewhere. -/
def applyEdit {α : Type*} {T : ℕ} (site : Fin T → Prop) [DecidablePred site]
    (alt : Fin T → α) (S : Fin T → α) : Fin T → α :=
  fun i => if site i then alt i else S i

end IntronBracket

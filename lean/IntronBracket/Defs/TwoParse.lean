-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi
public import IntronBracket.Defs.Perturbation

/-!
# Two-parse marginalization, cryptic-parse, and exon-decoupling models

This file defines the two-parse intron-bracket partition model, its piecewise-linear asymptotic
envelope and boundary-crossing margin, the ablation-dependent two-parse extension, the
four-weight cryptic-site extension, the factorized-boundary exon-decoupling parameterization,
and the 0th-order 3-periodic coding-versus-intron emission model.
-/

@[expose] public section

namespace IntronBracket

/-- Two-parse intron-bracket coupling `J_intron(α_d, α_a, Δ_I)` with
`x = exp(-α_d)`, `y = exp(-α_a)`, `c = exp(-Δ_I)`. -/
noncomputable def J_intron (α_d α_a Δ_I : ℝ) : ℝ :=
  couplingFromWeights
    (1 + Real.exp (-Δ_I))
    (Real.exp (-α_d) + Real.exp (-Δ_I))
    (Real.exp (-α_a) + Real.exp (-Δ_I))
    (Real.exp (-α_d) * Real.exp (-α_a) + Real.exp (-Δ_I))

/-- Normalized epistasis ratio `R_intron(α_d, α_a, Δ_I)` in the ablation-invariant
two-parse model. -/
noncomputable def R_intron (α_d α_a Δ_I : ℝ) : ℝ :=
  ratioFromWeights
    (1 + Real.exp (-Δ_I))
    (Real.exp (-α_d) + Real.exp (-Δ_I))
    (Real.exp (-α_a) + Real.exp (-Δ_I))
    (Real.exp (-α_d) * Real.exp (-α_a) + Real.exp (-Δ_I))

/-- Piecewise-linear asymptotic envelope
`J_pw(α_d, α_a, Δ_I) = min(α_d, Δ_I) + min(α_a, Δ_I) - min(α_d + α_a, Δ_I)`. -/
noncomputable def J_pw (α_d α_a Δ_I : ℝ) : ℝ :=
  min α_d Δ_I + min α_a Δ_I - min (α_d + α_a) Δ_I

/-- Distance to the nearest regime boundary crossing:
`η = min(|α_d - Δ_I|, |α_a - Δ_I|, |α_d + α_a - Δ_I|, Δ_I)`. -/
noncomputable def boundaryMargin (α_d α_a Δ_I : ℝ) : ℝ :=
  min (min |α_d - Δ_I| |α_a - Δ_I|) (min |α_d + α_a - Δ_I| Δ_I)

/-- Ablation-dependent two-parse coupling with relative weights
`Z_WT = 1 + c`, `Z_d = x + c*u`, `Z_a = y + c*v`, `Z_da = x*y + c*u*v`. -/
noncomputable def J_ablationDep (x y c u v : ℝ) : ℝ :=
  couplingFromWeights (1 + c) (x + c * u) (y + c * v) (x * y + c * u * v)

/-- Normalized epistasis ratio in the ablation-dependent two-parse model. -/
noncomputable def R_ablationDep (x y c u v : ℝ) : ℝ :=
  ratioFromWeights (1 + c) (x + c * u) (y + c * v) (x * y + c * u * v)

/-- Four-weight cryptic extension coupling with relative weights
`Z_WT = 1 + c_d + c_a + c_0`, `Z_d = x + c_d + c_a*x + c_0`,
`Z_a = y + c_d*y + c_a + c_0`, `Z_da = x*y + c_d*y + c_a*x + c_0`. -/
noncomputable def J_cryptic (x y c_d c_a c_0 : ℝ) : ℝ :=
  couplingFromWeights
    (1 + c_d + c_a + c_0)
    (x + c_d + c_a * x + c_0)
    (y + c_d * y + c_a + c_0)
    (x * y + c_d * y + c_a * x + c_0)

/-- Factorized-boundary plus exon-skipping coupling `J_exon(α_a1, α_d2, c₁, c₂, Δ_exon)`
with `x = exp(-α_a1)`, `y = exp(-α_d2)`, and `s = exp(-Δ_exon)`. -/
noncomputable def J_exon (α_a1 α_d2 c₁ c₂ Δ_exon : ℝ) : ℝ :=
  let x := Real.exp (-α_a1)
  let y := Real.exp (-α_d2)
  let s := Real.exp (-Δ_exon)
  couplingFromWeights
    ((1 + c₁) * (1 + c₂) + s)
    ((x + c₁) * (1 + c₂) + s)
    ((1 + c₁) * (y + c₂) + s)
    ((x + c₁) * (y + c₂) + s)

/-- Discrete Kullback-Leibler divergence `D_KL(P ‖ Q) = ∑ a, P a * log (P a / Q a)`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ a : α, P a * Real.log (P a / Q a)

/-- Reading-frame phase `(φ₀ + j) mod 3` as an element of `Fin 3`. -/
def phaseAt (φ₀ : Fin 3) (j : ℕ) : Fin 3 :=
  ⟨(φ₀.val + j) % 3, Nat.mod_lt (φ₀.val + j) (Nat.succ_pos 2)⟩

/-- Product probability of an exon sequence `S : Fin L → α` under an independent-site
(0th-order) 3-periodic coding emission model starting at frame phase `φ₀`. -/
noncomputable def periodicSeqProb {α : Type*} {L : ℕ}
    (P_coding : Fin 3 → α → ℝ) (φ₀ : Fin 3) (S : Fin L → α) : ℝ :=
  ∏ j : Fin L, P_coding (phaseAt φ₀ j.val) (S j)

/-- Product probability of an exon sequence `S : Fin L → α` under an independent-site
(0th-order) intron emission model. -/
noncomputable def intronSeqProb {α : Type*} {L : ℕ} (P_intron : α → ℝ) (S : Fin L → α) : ℝ :=
  ∏ j : Fin L, P_intron (S j)

/-- Sequence-level exon-skipping log-likelihood deficit
`Δ_exon(S) = log (P_cod(S) / P_int(S)) + Δ_frame(L mod 3) + Δ_prior`. -/
noncomputable def exonSkipDeficit {α : Type*} {L : ℕ}
    (P_coding : Fin 3 → α → ℝ) (P_intron : α → ℝ) (φ₀ : Fin 3)
    (Δ_frame : Fin 3 → ℝ) (Δ_prior : ℝ) (S : Fin L → α) : ℝ :=
  Real.log (periodicSeqProb P_coding φ₀ S / intronSeqProb P_intron S) +
    Δ_frame ⟨L % 3, Nat.mod_lt L (Nat.succ_pos 2)⟩ + Δ_prior

/-- Expected exon-skipping log-likelihood deficit under `S ~ P_cod`. -/
noncomputable def expectedExonSkipDeficit {α : Type*} [Fintype α] (L : ℕ)
    (P_coding : Fin 3 → α → ℝ) (P_intron : α → ℝ) (φ₀ : Fin 3)
    (Δ_frame : Fin 3 → ℝ) (Δ_prior : ℝ) : ℝ :=
  ∑ S : Fin L → α, periodicSeqProb P_coding φ₀ S *
    exonSkipDeficit P_coding P_intron φ₀ Δ_frame Δ_prior S

end IntronBracket

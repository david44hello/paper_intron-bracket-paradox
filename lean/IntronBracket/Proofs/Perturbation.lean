-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntronBracket.Defs.Perturbation
import Mathlib.Tactic.Ring

public section

namespace IntronBracket

open Real

theorem eq_3_spatial_decomp_proof {α : Type*} {T : ℕ}
    (ℓ : Fin T → (Fin T → α) → ℝ) (S_WT S_a S_b S_ab : Fin T → α) :
    secondOrderCoupling (totalLogLik ℓ S_WT) (totalLogLik ℓ S_a)
        (totalLogLik ℓ S_b) (totalLogLik ℓ S_ab) =
      ∑ t : Fin T, spatialAttribution ℓ S_WT S_a S_b S_ab t := by
  simp only [spatialAttribution, secondOrderCoupling, totalLogLik,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem sec_2_2_norm_invariance_proof {Z_WT Z_a Z_b Z_ab Z_tot : ℝ}
    (hWT : 0 < Z_WT) (ha : 0 < Z_a) (hb : 0 < Z_b) (hab : 0 < Z_ab) (htot : 0 < Z_tot) :
    couplingFromWeights (Z_WT / Z_tot) (Z_a / Z_tot) (Z_b / Z_tot) (Z_ab / Z_tot) =
        couplingFromWeights Z_WT Z_a Z_b Z_ab ∧
      singleShift (Real.log (Z_WT / Z_tot)) (Real.log (Z_a / Z_tot)) =
        singleShift (Real.log Z_WT) (Real.log Z_a) := by
  simp only [couplingFromWeights, secondOrderCoupling, singleShift, Real.log_div hWT.ne' htot.ne',
    Real.log_div ha.ne' htot.ne', Real.log_div hb.ne' htot.ne', Real.log_div hab.ne' htot.ne']
  constructor <;> ring

theorem cor_2_5_causal_vanishing_proof {α : Type*} {T : ℕ}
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
            (applyEdit siteB altB (applyEdit siteA altA S_WT)) t := by
  have prefix_fixed (t : Fin T) (ht : t < b₀) (S : Fin T → α) :
      ℓ t (applyEdit siteB altB S) = ℓ t S := by
    apply h_causal
    intro i hi
    have hno : ¬siteB i := fun h => (lt_of_le_of_lt hi ht).not_ge (h_later i h)
    exact ite_eq_right hno
  have zero_before (t : Fin T) (ht : t < b₀) :
      spatialAttribution ℓ S_WT (applyEdit siteA altA S_WT)
        (applyEdit siteB altB S_WT) (applyEdit siteB altB (applyEdit siteA altA S_WT)) t = 0 := by
    unfold spatialAttribution secondOrderCoupling
    rw [prefix_fixed t ht, prefix_fixed t ht]
    ring
  refine ⟨zero_before, ?_⟩
  rw [eq_3_spatial_decomp_proof]
  exact (Finset.sum_filter_of_ne fun t _ h => le_of_not_gt fun ht => h (zero_before t ht)).symm

end IntronBracket

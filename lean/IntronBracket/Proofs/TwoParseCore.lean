-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntronBracket.Defs.TwoParse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section

namespace IntronBracket

open Real Filter Topology

/-- A common normalization drops out of the four-term log contrast. -/
lemma cross_ratio {w p q z : ℝ} (hw : 0 < w) (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) :
    couplingFromWeights w p q z = log (z*w/(p*q)) := by
  unfold couplingFromWeights secondOrderCoupling
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hz.ne' hw.ne',
    Real.log_mul hp.ne' hq.ne']
  ring

lemma normalized_cross_ratio {w p q z : ℝ} (hw : 0 < w) (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) :
    ratioFromWeights w p q z = log (z*w/(p*q)) / min (log (w/p)) (log (w/q)) := by
  rw [← cross_ratio hw hp hq hz, Real.log_div hw.ne' hp.ne', Real.log_div hw.ne' hq.ne']
  simp only [ratioFromWeights, epistasisRatio, couplingFromWeights, singleShift, neg_sub]

lemma contrast_sign {w p q z : ℝ} (hw : 0 < w) (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) :
    0 < log (z * w / (p * q)) ↔ 0 < z * w - p * q := by
  rw [Real.log_pos_iff (by positivity), lt_div_iff₀ (by positivity), one_mul, sub_pos]

lemma contrast_expansion {w p q z t : ℝ} (hp : 0 < p) (hq : 0 < q) (heq : z * w - p * q = t) :
    log (z*w/(p*q)) = log (1 + t/(p*q)) := by
  congr 1
  rw [← heq, sub_div, div_self (by positivity : p*q ≠ 0)]
  ring

lemma two_penalties {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hx1 : x < 1) (hy1 : y < 1)
    (hc : 0 < c) :
    0 < log ((x*y+c)*(1+c)/((x+c)*(y+c))) ∧
    log ((x*y+c)*(1+c)/((x+c)*(y+c))) < min (log ((1+c)/(x+c))) (log ((1+c)/(y+c))) := by
  have hab : 0 < (x*y+c)*(1+c)/((x+c)*(y+c)) := by positivity
  constructor
  · rw [contrast_sign (by positivity) (by positivity) (by positivity) (by positivity),
        show (x*y+c)*(1+c) - (x+c)*(y+c) = c*(1-x)*(1-y) by ring]
    exact mul_pos (mul_pos hc (sub_pos.mpr hx1)) (sub_pos.mpr hy1)
  · apply lt_min <;> apply Real.log_lt_log hab <;> field_simp
    · exact add_lt_add_left (mul_lt_of_lt_one_left hy hx1) _
    · exact add_lt_add_left (mul_lt_of_lt_one_right hx hy1) _

lemma J_eq (a b d : ℝ) :
    J_intron a b d = log ((exp (-a) * exp (-b)+exp (-d)) * (1+exp (-d)) /
      ((exp (-a)+exp (-d)) * (exp (-b)+exp (-d)))) :=
  cross_ratio (by positivity) (by positivity) (by positivity) (by positivity)

lemma R_eq (a b d : ℝ) :
    R_intron a b d = log ((exp (-a) * exp (-b)+exp (-d)) * (1+exp (-d)) /
        ((exp (-a)+exp (-d)) * (exp (-b)+exp (-d)))) /
      min (log ((1+exp (-d))/(exp (-a)+exp (-d))))
        (log ((1+exp (-d))/(exp (-b)+exp (-d)))) :=
  normalized_cross_ratio (by positivity) (by positivity) (by positivity) (by positivity)

theorem thm_2_1_part1_proof {α_d α_a Δ_I : ℝ} (hd : 0 < α_d) (ha : 0 < α_a) :
    J_intron α_d α_a Δ_I =
        Real.log (((Real.exp (-α_d) * Real.exp (-α_a) + Real.exp (-Δ_I)) *
          (1 + Real.exp (-Δ_I))) /
          ((Real.exp (-α_d) + Real.exp (-Δ_I)) *
          (Real.exp (-α_a) + Real.exp (-Δ_I)))) ∧
      J_intron α_d α_a Δ_I =
        Real.log (1 + (Real.exp (-Δ_I) * (1 - Real.exp (-α_d)) * (1 - Real.exp (-α_a))) /
          ((Real.exp (-α_d) + Real.exp (-Δ_I)) *
          (Real.exp (-α_a) + Real.exp (-Δ_I)))) ∧
      0 < J_intron α_d α_a Δ_I := by
  rw [J_eq]
  refine ⟨rfl, contrast_expansion (by positivity) (by positivity) (by ring), ?_⟩
  exact (two_penalties (exp_pos _) (exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)) (exp_pos _)).1
/-- A two-sided estimate for the linearization of the logarithm. -/
lemma log_increment {z : ℝ} (hz : 0 ≤ z) :
    z - z^2 ≤ log (1+z) ∧ log (1+z) ≤ z := by
  have hp : 0 < 1+z := by positivity
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [le_sub_iff_add_le, ← one_div, ← le_sub_iff_add_le', div_le_iff₀ hp]
    nlinarith [pow_nonneg hz 3]
  · linarith [Real.log_le_sub_one_of_pos hp]

lemma soft_min_formula (u d : ℝ) :
    log (exp (-u) + exp (-d)) = -min u d + log (1 + exp (-|u-d|)) := by
  have hp : 0 < 1 + exp (-|u-d|) := by positivity
  conv_rhs => lhs; rw [← Real.log_exp (-min u d)]
  rw [← Real.log_mul (Real.exp_pos _).ne' hp.ne', mul_add, mul_one, ← Real.exp_add]
  rcases le_total u d with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), show -u + - -(u-d) = -d by ring]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), show -d + -(u-d) = -u by ring, add_comm]

-- Retain the parameter domain of the statement. The identity holds for all real inputs.
set_option linter.unusedVariables false in
theorem thm_2_1_part2_signed_error_proof {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) :
    J_intron α_d α_a Δ_I - J_pw α_d α_a Δ_I =
      Real.log (1 + Real.exp (-|α_d + α_a - Δ_I|)) +
        Real.log (1 + Real.exp (-Δ_I)) -
        Real.log (1 + Real.exp (-|α_d - Δ_I|)) -
        Real.log (1 + Real.exp (-|α_a - Δ_I|)) := by
  unfold J_intron J_pw couplingFromWeights secondOrderCoupling
  rw [← Real.exp_add, ← neg_add, soft_min_formula, soft_min_formula, soft_min_formula]
  ring
lemma lse_correction (v : ℝ) (hv : 0 ≤ v) :
    0 < log (1+exp (-v)) ∧ log (1+exp (-v)) ≤ log 2 ∧ log (1+exp (-v)) ≤ exp (-v) := by
  refine ⟨Real.log_pos (by linarith [Real.exp_pos (-v)]), ?_, (log_increment (Real.exp_pos _).le).2⟩
  apply Real.log_le_log (by positivity)
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)]

lemma lse_uniform (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |log (1+exp (-p)) + log (1+exp (-q)) - log (1+exp (-r)) - log (1+exp (-s))| <
      2 * log 2 := by
  obtain ⟨p₀,p₁,_⟩ := lse_correction p hp
  obtain ⟨q₀,q₁,_⟩ := lse_correction q hq
  obtain ⟨r₀,r₁,_⟩ := lse_correction r hr
  obtain ⟨s₀,s₁,_⟩ := lse_correction s hs
  rw [abs_lt]
  constructor <;> linarith

lemma lse_decay (p q r s m : ℝ) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hs : m ≤ s) :
    |log (1+exp (-p)) + log (1+exp (-q)) - log (1+exp (-r)) - log (1+exp (-s))| ≤
      2 * exp (-m) := by
  have h : ∀ t : ℝ, m ≤ t → 0 ≤ log (1+exp (-t)) ∧ log (1+exp (-t)) ≤ exp (-m) :=
    fun t ht => ⟨Real.log_nonneg (by linarith [Real.exp_pos (-t)]),
      (log_increment (Real.exp_pos _).le).2.trans (Real.exp_le_exp.mpr (neg_le_neg ht))⟩
  rw [abs_le]
  constructor <;> linarith [h p hp, h q hq, h r hr, h s hs]

theorem thm_2_1_part2_uniform_bound_proof {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) :
    |J_intron α_d α_a Δ_I - J_pw α_d α_a Δ_I| < 2 * Real.log 2 := by
  rw [thm_2_1_part2_signed_error_proof hd ha hΔ]
  exact lse_uniform _ _ _ _ (abs_nonneg _) hΔ.le (abs_nonneg _) (abs_nonneg _)

theorem thm_2_1_part2_sharpness_proof :
    Tendsto (fun t : ℝ => J_intron t t t - J_pw t t t) atTop (nhds (-(2 * Real.log 2))) ∧
      Tendsto (fun t : ℝ => |J_intron t t t - J_pw t t t|) atTop (nhds (2 * Real.log 2)) := by
  have he : Tendsto (fun d : ℝ => log (1+exp (-d))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by norm_num)
  have hlim := ((he.add he).sub_const (log 2)).sub_const (log 2)
  rw [show (0:ℝ) + 0 - log 2 - log 2 = -(2*log 2) by ring] at hlim
  have h : Tendsto (fun t : ℝ => J_intron t t t - J_pw t t t) atTop (𝓝 (-(2 * log 2))) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    simp only [thm_2_1_part2_signed_error_proof hd hd hd, add_sub_cancel_right, abs_of_nonneg hd.le,
      sub_self, abs_zero, neg_zero, Real.exp_zero, one_add_one_eq_two]
  refine ⟨h, ?_⟩
  have hpos : 0 ≤ 2 * log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  simpa only [abs_neg, abs_of_nonneg hpos] using h.abs

theorem thm_2_1_part2_exp_decay_proof {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) :
    |J_intron α_d α_a Δ_I - J_pw α_d α_a Δ_I| ≤
      2 * Real.exp (-boundaryMargin α_d α_a Δ_I) := by
  rw [thm_2_1_part2_signed_error_proof hd ha hΔ]
  exact lse_decay _ _ _ _ _ ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))

theorem thm_2_1_part2_non_onesided_proof :
    J_pw (Real.log 2) (Real.log 2) (2 * Real.log 2) = 0 ∧
      J_intron (Real.log 2) (Real.log 2) (2 * Real.log 2) = Real.log (10 / 9) ∧
      0 < J_intron (Real.log 2) (Real.log 2) (2 * Real.log 2) ∧
      J_intron (Real.log 2) (Real.log 2) (Real.log 2) <
        J_pw (Real.log 2) (Real.log 2) (Real.log 2) := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  have h₂ := thm_2_1_part1_proof (Δ_I := 2 * log 2) h h
  refine ⟨?_, ?_, h₂.2.2, ?_⟩
  · unfold J_pw
    rw [min_eq_left (show log 2 ≤ 2 * log 2 by linarith),
      min_eq_left (show log 2 + log 2 ≤ 2 * log 2 by linarith)]
    ring
  · rw [h₂.1, two_mul, Real.exp_neg, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    congr 1
    norm_num
  · unfold J_pw
    rw [J_eq, min_self, min_eq_right (show log 2 ≤ log 2 + log 2 by linarith),
      add_sub_cancel_right, Real.exp_neg, Real.exp_log (by norm_num)]
    apply Real.log_lt_log <;> norm_num

end IntronBracket

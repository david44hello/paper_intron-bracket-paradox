-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntronBracket.Proofs.TwoParseCore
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

open Real Filter Topology Asymptotics

theorem cor_2_3_ratio_bounds_proof {α_d α_a Δ_I : ℝ} (hd : 0 < α_d) (ha : 0 < α_a) :
    singleShift (Real.log (1 + Real.exp (-Δ_I)))
        (Real.log (Real.exp (-α_d) + Real.exp (-Δ_I))) < 0 ∧
      singleShift (Real.log (1 + Real.exp (-Δ_I)))
        (Real.log (Real.exp (-α_a) + Real.exp (-Δ_I))) < 0 ∧
      0 < R_intron α_d α_a Δ_I ∧
      R_intron α_d α_a Δ_I < 1 := by
  have hx := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hy := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  obtain ⟨hj,hb⟩ := two_penalties (exp_pos _) (exp_pos _) hx hy (exp_pos (-Δ_I))
  have hmin := hj.trans hb
  unfold singleShift
  rw [R_eq]
  refine ⟨sub_neg.mpr (Real.log_lt_log (by positivity) (by gcongr)),
    sub_neg.mpr (Real.log_lt_log (by positivity) (by gcongr)), div_pos hj hmin, ?_⟩
  exact (div_lt_one hmin).mpr hb

/-- The gap to the smaller single loss, scaled by that loss. The factor
`1 - y` cancels without requiring a lower cutoff on the loss. -/
lemma relative_gap_bound {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    log ((x+c)/(x*y+c)) ≤ 2 * (x/c) * log ((1+c)/(y+c)) := by
  have htop : 0 < 1 + c := by positivity
  have hbot : 0 < x*y + c := by positivity
  have hlow : (1-y) / (1+c) ≤ log ((1+c)/(y+c)) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (1+c)/(y+c) by positivity)
    rwa [inv_div, one_sub_div htop.ne', show 1+c-(y+c) = 1-y by ring] at h
  have hx0 : 0 ≤ x * (1-y) := mul_nonneg hx.le (sub_nonneg.mpr hy1.le)
  calc
    _ ≤ (x+c)/(x*y+c) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = x * (1-y) / (x*y+c) := by rw [div_sub_one hbot.ne']; ring
    _ ≤ x * (1-y) / c := div_le_div_of_nonneg_left hx0 hc (le_add_of_nonneg_left (by positivity))
    _ = (1+c) * (x/c) * ((1-y)/(1+c)) := by field_simp
    _ ≤ 2 * (x/c) * log ((1+c)/(y+c)) := by
      have hy0 : 0 < 1-y := sub_pos.mpr hy1
      have h₂ : 1 + c ≤ 2 := by linarith
      gcongr

lemma small_penalty_gap {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hxy : x ≤ y) :
    1 - log ((x*y+c)*(1+c)/((x+c)*(y+c))) /
      min (log ((1+c)/(x+c))) (log ((1+c)/(y+c))) ≤ 2 * (x/c) := by
  have horder : (1+c)/(y+c) ≤ (1+c)/(x+c) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have hpos : 0 < log ((1+c)/(y+c)) := Real.log_pos (by
    rw [lt_div_iff₀ (by positivity), one_mul]
    linarith)
  rw [min_eq_right (Real.log_le_log (by positivity) horder), one_sub_div hpos.ne',
    div_le_iff₀ hpos]
  have heq : log ((1+c)/(y+c)) - log ((x*y+c)*(1+c)/((x+c)*(y+c))) =
      log ((x+c)/(x*y+c)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [heq]
  exact relative_gap_bound hx hy hy1 hc hc1

lemma ratio_control (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) :
    1 - R_intron a b d ≤ 2 * exp (d - max a b) := by
  have hd1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  rw [R_eq, show d - max a b = -max a b - -d by ring, Real.exp_sub]
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    exact small_penalty_gap (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)) (Real.exp_pos _) hd1
      (Real.exp_le_exp.mpr (neg_le_neg h))
  · rw [max_eq_right h, mul_comm (exp (-a)) (exp (-b)),
        mul_comm (exp (-a)+exp (-d)) (exp (-b)+exp (-d)), min_comm]
    exact small_penalty_gap (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)) (Real.exp_pos _) hd1
      (Real.exp_le_exp.mpr (neg_le_neg h))

/-! ## Approximating the contrast on rays -/

lemma scaled_error {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hm : 0 < boundaryMargin a b d) :
    Tendsto (fun t : ℝ => J_intron (t*a) (t*b) (t*d) - t * J_pw a b d)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t * boundaryMargin a b d) atTop atTop :=
    tendsto_id.atTop_mul_const hm
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul 2
  rw [mul_zero] at he
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hpw : J_pw (t*a) (t*b) (t*d) = t * J_pw a b d := by
    simp only [J_pw, mul_sub, mul_add, mul_min_of_nonneg _ _ ht.le]
  have margin : boundaryMargin (t*a) (t*b) (t*d) = t * boundaryMargin a b d := by
    simp only [boundaryMargin, mul_min_of_nonneg _ _ ht.le, ← mul_add, ← mul_sub,
      abs_mul, abs_of_pos ht]
  have h := thm_2_1_part2_exp_decay_proof (mul_pos ht ha) (mul_pos ht hb) (mul_pos ht hd)
  rw [hpw, margin] at h
  exact h

lemma scaled_loss {a d : ℝ} (h : a < d) (hd : 0 < d) :
    Tendsto (fun t : ℝ => -singleShift (log (1+exp (-(t*d))))
        (log (exp (-(t*a))+exp (-(t*d)))) / t) atTop (𝓝 a) := by
  have small (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t : ℝ => log (1 + exp (-(t*r)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t*r) atTop atTop := tendsto_id.atTop_mul_const hr
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [add_zero, Real.log_one, Function.comp_def] using (he.const_add 1).log (by norm_num)
  have h₁ := ((small d hd).sub (small (d-a) (sub_pos.mpr h))).div_atTop
    (tendsto_id : Tendsto (@id ℝ) atTop atTop)
  have h₂ := h₁.const_add a
  rw [add_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  dsimp only [id, singleShift]
  rw [soft_min_formula, min_eq_left (mul_le_mul_of_nonneg_left h.le ht.le),
    abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h.le ht.le)),
    mul_sub, neg_sub]
  field_simp
  ring
lemma pw_near (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (h : d ≤ max a b) :
    min a d + min b d - min (a+b) d = min d (min a b) := by
  rw [min_eq_right (show d ≤ a+b from h.trans (max_le (by linarith) (by linarith)))]
  simp only [min_def, max_def] at *
  split_ifs at * <;> linarith

theorem thm_2_1_regimes_I_II_proof {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hΔ : 0 < Δ_I) (hlt : Δ_I < max α_d α_a) :
    J_pw α_d α_a Δ_I = min Δ_I (min α_d α_a) ∧
      1 - R_intron α_d α_a Δ_I ≤ 2 * Real.exp (Δ_I - max α_d α_a) ∧
      Tendsto (fun β : ℝ => R_intron (β * α_d) (β * α_a) (β * Δ_I)) atTop (nhds 1) ∧
      (Δ_I ≠ min α_d α_a →
        Tendsto (fun β : ℝ => J_intron (β * α_d) (β * α_a) (β * Δ_I) -
          β * min Δ_I (min α_d α_a)) atTop (nhds 0)) := by
  have hpw : J_pw α_d α_a Δ_I = min Δ_I (min α_d α_a) := pw_near _ _ _ hd ha hlt.le
  refine ⟨hpw, ratio_control _ _ _ hd ha hΔ.le, ?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => t * (max α_d α_a - Δ_I)) atTop atTop :=
      tendsto_id.atTop_mul_const (sub_pos.mpr hlt)
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul 2
    have hl := he.const_sub 1
    rw [mul_zero, sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have h := ratio_control _ _ _ (mul_pos ht hd) (mul_pos ht ha) (mul_pos ht hΔ).le
      rw [← mul_max_of_nonneg _ _ ht.le, ← mul_sub, ← neg_sub (max α_d α_a) Δ_I, mul_neg] at h
      exact sub_le_comm.mp h
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (cor_2_3_ratio_bounds_proof (mul_pos ht hd) (mul_pos ht ha)).2.2.2.le
  · intro hne
    have hs : Δ_I < α_d + α_a := hlt.trans_le (max_le (by linarith) (by linarith))
    have hd' : α_d ≠ Δ_I := by
      intro h
      rw [h] at hlt hne
      exact hne (min_eq_left ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _)).le).symm
    have ha' : α_a ≠ Δ_I := by
      intro h
      rw [h] at hlt hne
      exact hne (min_eq_right ((lt_max_iff.mp hlt).resolve_right (lt_irrefl _)).le).symm
    rw [← hpw]
    exact scaled_error hd ha hΔ (lt_min (lt_min (abs_sub_pos.mpr hd') (abs_sub_pos.mpr ha'))
      (lt_min (abs_sub_pos.mpr hs.ne') hΔ))

theorem thm_2_1_regime_III_proof {α_d α_a Δ_I : ℝ}
    (hd : 0 < α_d) (ha : 0 < α_a) (hgt : max α_d α_a < Δ_I) (hlt : Δ_I < α_d + α_a) :
    J_pw α_d α_a Δ_I = α_d + α_a - Δ_I ∧
      0 < (α_d + α_a - Δ_I) / min α_d α_a ∧
      (α_d + α_a - Δ_I) / min α_d α_a < 1 ∧
      Tendsto (fun β : ℝ => J_intron (β * α_d) (β * α_a) (β * Δ_I) -
        β * (α_d + α_a - Δ_I)) atTop (nhds 0) ∧
      Tendsto (fun β : ℝ => R_intron (β * α_d) (β * α_a) (β * Δ_I))
        atTop (nhds ((α_d + α_a - Δ_I) / min α_d α_a)) := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hgt
  have hΔ := hd.trans h₁
  have hpw : J_pw α_d α_a Δ_I = α_d + α_a - Δ_I := by
    rw [J_pw, min_eq_left h₁.le, min_eq_left h₂.le, min_eq_right hlt.le]
  have hmin := lt_min hd ha
  have he := scaled_error hd ha hΔ (lt_min (lt_min (abs_sub_pos.mpr h₁.ne)
    (abs_sub_pos.mpr h₂.ne)) (lt_min (abs_sub_pos.mpr hlt.ne') hΔ))
  rw [hpw] at he
  refine ⟨hpw, div_pos (sub_pos.mpr hlt) hmin,
    (div_lt_one hmin).mpr (lt_min (by linarith) (by linarith)), he, ?_⟩
  have hj : Tendsto (fun t : ℝ => J_intron (t*α_d) (t*α_a) (t*Δ_I) / t)
      atTop (𝓝 (α_d + α_a - Δ_I)) := by
    have h := (he.div_atTop (tendsto_id : Tendsto (@id ℝ) atTop atTop)).add_const
      (α_d + α_a - Δ_I)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp only [id]
    field_simp
    ring
  have hdif := (scaled_loss h₁ hΔ).min (scaled_loss h₂ hΔ)
  refine (hj.div hdif hmin.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply, min_div_div_right ht.le, div_div_div_cancel_right₀ ht.ne']
  rfl
/-- Factor out the two positive reference weights before linearizing. -/
lemma log_shift (u d : ℝ) :
    log (exp (-u) + exp (-d)) = -u + log (1 + exp (-d) * exp u) := by
  conv_rhs => lhs; rw [← Real.log_exp (-u)]
  rw [← Real.log_mul (by positivity) (by positivity), mul_add, mul_one,
    mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

lemma contrast_quadratic (a b d : ℝ) :
    |(log (exp (-a) * exp (-b) + exp (-d)) + log (1 + exp (-d)) -
        log (exp (-a) + exp (-d)) - log (exp (-b) + exp (-d))) -
        exp (-d) * (exp a - 1) * (exp b - 1)| ≤
      (exp (a+b)^2 + 1 + exp a ^ 2 + exp b ^ 2) * exp (-(2*d)) := by
  rw [← Real.exp_add, ← neg_add, log_shift, log_shift, log_shift,
    show -(2*d) = -d + -d by ring, Real.exp_add (-d) (-d), Real.exp_add a b]
  have h₀ := log_increment (Real.exp_pos (-d)).le
  have h₁ := log_increment (show 0 ≤ exp (-d) * exp a by positivity)
  have h₂ := log_increment (show 0 ≤ exp (-d) * exp b by positivity)
  have h₃ := log_increment (show 0 ≤ exp (-d) * (exp a * exp b) by positivity)
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (exp (-d) * exp a), sq_nonneg (exp (-d) * exp b)]
  · linarith [sq_nonneg (exp (-d)), sq_nonneg (exp (-d) * (exp a * exp b))]
lemma weak_weight_limits {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx1 : x < 1) (hy1 : y < 1) :
    Tendsto (fun d : ℝ => log ((x*y+exp (-d)) * (1+exp (-d)) /
        ((x+exp (-d))*(y+exp (-d))))) atTop (𝓝 0) ∧
    Tendsto (fun d : ℝ => log ((x*y+exp (-d)) * (1+exp (-d)) /
        ((x+exp (-d))*(y+exp (-d)))) /
        min (log ((1+exp (-d))/(x+exp (-d)))) (log ((1+exp (-d))/(y+exp (-d)))))
      atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have htop := he.const_add 1
  have hx' := he.const_add x
  have hy' := he.const_add y
  have hbot := hx'.mul hy'
  have hj := ((((he.const_add (x*y)).mul htop).div hbot (by positivity)).log (by positivity))
  have hmin := ((htop.div hx' (by positivity)).log (by positivity)).min
      ((htop.div hy' (by positivity)).log (by positivity))
  simp only [add_zero, mul_one, div_self (mul_pos hx hy).ne', Real.log_one] at hj hmin
  have hpos : 0 < min (log (1/x)) (log (1/y)) :=
    lt_min (Real.log_pos ((lt_div_iff₀ hx).mpr (by linarith)))
           (Real.log_pos ((lt_div_iff₀ hy).mpr (by linarith)))
  have hr := hj.div hmin hpos.ne'
  rw [zero_div] at hr
  exact ⟨hj, hr⟩

theorem thm_2_1_regime_IV_proof {α_d α_a : ℝ} (hd : 0 < α_d) (ha : 0 < α_a) :
    (fun Δ_I : ℝ => J_intron α_d α_a Δ_I -
        Real.exp (-Δ_I) * (Real.exp α_d - 1) * (Real.exp α_a - 1)) =O[atTop]
      (fun Δ_I : ℝ => Real.exp (-(2 * Δ_I))) ∧
      Tendsto (fun Δ_I : ℝ => J_intron α_d α_a Δ_I) atTop (nhds 0) ∧
      Tendsto (fun Δ_I : ℝ => R_intron α_d α_a Δ_I) atTop (nhds 0) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨exp (α_d+α_a)^2 + 1 + exp α_d^2 + exp α_a^2, .of_forall fun d => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := contrast_quadratic α_d α_a d
    unfold J_intron couplingFromWeights secondOrderCoupling
    convert h using 3
    ring
  · simp only [J_eq, R_eq]
    exact weak_weight_limits (exp_pos _) (exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))

/-! ## Alternative emission and four-weight extensions -/

theorem rem_2_2_ablation_dep_det_proof {x y c u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    (x * y + c * u * v) * (1 + c) - (x + c * u) * (y + c * v) = c * (x - u) * (y - v) ∧
      (0 < J_ablationDep x y c u v ↔ 0 < (x - u) * (y - v)) ∧
      (J_ablationDep x y c u v < 0 ↔ (x - u) * (y - v) < 0) := by
  have he : (x*y+c*u*v)*(1+c) - (x+c*u)*(y+c*v) = c*((x-u)*(y-v)) := by ring
  refine ⟨by ring, ?_, ?_⟩ <;>
    rw [J_ablationDep, cross_ratio (by positivity) (by positivity) (by positivity) (by positivity)]
  · rw [contrast_sign (by positivity) (by positivity) (by positivity) (by positivity),
        he, mul_pos_iff_of_pos_left hc]
  · rw [Real.log_neg_iff (by positivity), div_lt_one (by positivity),
        ← sub_neg, he]
    exact ⟨fun h => lt_of_not_ge fun hn => h.not_ge (mul_nonneg hc.le hn),
      mul_neg_of_pos_of_neg hc⟩
/-- Certify the four-place rounding by comparing 16 times the numerator
with 29 times the denominator. Their difference is the log of a rational
number very close to 1, where elementary logarithm bounds suffice. -/
lemma numerical_ratio :
    1.81255 < log (1001/160) / log (11/4) ∧ log (1001/160) / log (11/4) < 1.81265 := by
  have hpos : 0 < log (11/4) := Real.log_pos (by norm_num)
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 11/4 by norm_num)
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < 11/10 by norm_num)
  have hq := Real.log_le_sub_one_of_pos (show (0:ℝ) < (11/4)/(11/10)^10 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hq
  have hr : (0:ℝ) < (1001/160)^16 / (11/4)^29 := by positivity
  have h₁ := Real.one_sub_inv_le_log_of_pos hr
  have h₂ := Real.log_le_sub_one_of_pos hr
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h₁ h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂ hq
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith

theorem rem_2_2_R_gt_one_witness_proof :
    (1 + (1 / 10 : ℝ) = 11 / 10) ∧
      ((1 / 10 : ℝ) + (1 / 10) * 3 = 4 / 10) ∧
      ((1 / 10 : ℝ) * (1 / 10) + (1 / 10) * 3 * 3 = 91 / 100) ∧
      singleShift (Real.log (1 + (1 / 10 : ℝ))) (Real.log ((1 / 10 : ℝ) + (1 / 10) * 3)) < 0 ∧
      1 < R_ablationDep (1 / 10) (1 / 10) (1 / 10) 3 3 ∧
      (181255 / 100000 : ℝ) < R_ablationDep (1 / 10) (1 / 10) (1 / 10) 3 3 ∧
      R_ablationDep (1 / 10) (1 / 10) (1 / 10) 3 3 < (181265 / 100000 : ℝ) := by
  have hr : R_ablationDep (1/10) (1/10) (1/10) 3 3 = log (1001/160) / log (11/4) := by
    rw [R_ablationDep, normalized_cross_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      min_self]
    norm_num
  rw [hr, singleShift, sub_neg]
  obtain ⟨h₁,h₂⟩ := numerical_ratio
  refine ⟨by norm_num, by norm_num, by norm_num, Real.log_lt_log (by norm_num) (by norm_num),
    ?_, ?_, ?_⟩ <;> linarith

theorem cor_2_3_cryptic_det_proof {x y c_d c_a c_0 : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hcd : 0 ≤ c_d) (hca : 0 ≤ c_a) (hc0 : 0 ≤ c_0) :
    (x * y + c_d * y + c_a * x + c_0) * (1 + c_d + c_a + c_0) -
        (x + c_d + c_a * x + c_0) * (y + c_d * y + c_a + c_0) =
      (1 - x) * (1 - y) * (c_0 - c_d * c_a) ∧
      (0 < J_cryptic x y c_d c_a c_0 ↔ c_d * c_a < c_0) := by
  have hdet : (x*y+c_d*y+c_a*x+c_0) * (1+c_d+c_a+c_0) -
      (x+c_d+c_a*x+c_0) * (y+c_d*y+c_a+c_0) = (1-x)*(1-y)*(c_0-c_d*c_a) := by ring
  refine ⟨hdet, ?_⟩
  rw [J_cryptic, cross_ratio (by positivity) (by positivity) (by positivity) (by positivity),
    contrast_sign (by positivity) (by positivity) (by positivity) (by positivity), hdet,
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1)), sub_pos]

theorem cor_2_3_cryptic_witness_proof {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    (1 / 20 : ℝ) < 1 / 5 ∧
      (1 / 20 : ℝ) - (1 / 5) * (1 / 5) = 1 / 100 ∧
      0 < J_cryptic x y (1 / 5) (1 / 5) (1 / 20) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact (cor_2_3_cryptic_det_proof hx0 hx1 hy0 hy1
    (by norm_num) (by norm_num) (by norm_num)).2.mpr (by norm_num)

end IntronBracket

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

lemma exon_coupling {x y l r s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx1 : x < 1) (hy1 : y < 1) (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : 0 < s) :
    let w := (1+l)*(1+r)+s
    let p := (x+l)*(1+r)+s
    let q := (1+l)*(y+r)+s
    let z := (x+l)*(y+r)+s
    z*w - p*q = s*(1-x)*(1-y) ∧
      0 < log (z*w/(p*q)) ∧ log (z*w/(p*q)) ≤ s/((x+l)*(y+r)) ∧
      s/((x+l)*(y+r)) ≤ s/(x*y) := by
  intro w p q z
  have hw : 0 < w := by unfold w; positivity
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hz : 0 < z := by unfold z; positivity
  have hdet : z*w - p*q = s*(1-x)*(1-y) := by unfold w p q z; ring
  have hnum := mul_pos (mul_pos hs (sub_pos.mpr hx1)) (sub_pos.mpr hy1)
  refine ⟨hdet, (contrast_sign hw hp hq hz).mpr (hdet.symm ▸ hnum), ?_,
    div_le_div_of_nonneg_left hs.le (mul_pos hx hy) ?_⟩
  · have hp' : x + l ≤ p := by unfold p; nlinarith [mul_nonneg (show 0 ≤ x+l by positivity) hr]
    have hq' : y + r ≤ q := by unfold q; nlinarith [mul_nonneg hl (show 0 ≤ y+r by positivity)]
    have hupper : s*(1-x)*(1-y) ≤ s := by
      calc
        _ ≤ s * 1 * 1 := by
          have hxx := sub_pos.mpr hx1
          gcongr <;> linarith
        _ = s := by ring
    rw [contrast_expansion hp hq hdet]
    exact (log_increment (div_pos hnum (mul_pos hp hq)).le).2.trans
      (div_le_div₀ hs.le hupper (by positivity) (by gcongr))
  · gcongr <;> linarith


theorem prop_2_4_exon_bound_proof {α_a1 α_d2 c₁ c₂ Δ_exon : ℝ}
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
        Real.exp (α_a1 + α_d2 - Δ_exon) := by
  have h := exon_coupling (exp_pos (-α_a1)) (exp_pos (-α_d2))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha1))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd2)) hc1 hc2 (exp_pos (-Δ_exon))
  unfold J_exon
  dsimp only
  rw [cross_ratio (by positivity) (by positivity) (by positivity) (by positivity)]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans_eq ?_⟩
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

/-- Integrating a function of one coordinate under a finite product law
leaves just that coordinate's marginal. -/
lemma marginal_sum {α : Type*} [Fintype α] {L : ℕ}
    (p : Fin L → α → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (j : Fin L) (f : α → ℝ) :
    ∑ S : Fin L → α, (∏ i, p i (S i)) * f (S j) = ∑ a, p j a * f a := by
  let v (i : Fin L) (a : α) := if i = j then f a else 1
  have one_factor (S : Fin L → α) : ∏ i, v i (S i) = f (S j) := by
    simp [v, Finset.prod_ite_eq']
  calc
    _ = ∑ S : Fin L → α, ∏ i, (p i (S i) * v i (S i)) := by
      simp only [Finset.prod_mul_distrib, one_factor]
    _ = ∏ i, ∑ a, p i a * v i a :=
      (Fintype.prod_sum (κ := fun _ : Fin L => α) (fun i a => p i a * v i a)).symm
    _ = _ := by
      rw [Finset.prod_eq_single j]
      · simp [v]
      · intro i _ hij
        simp [v, hij, hp]
      · simp

/-- On positive-mass words the log of a product splits. A zero-mass
word contributes zero before or after splitting, regardless of its log. -/
lemma product_log_sum {α : Type*} [Fintype α] {L : ℕ}
    (p : Fin L → α → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (q : α → ℝ)
    (hp₀ : ∀ i a, 0 ≤ p i a) (hq : ∀ i a, 0 < p i a → 0 < q a) :
    ∑ S : Fin L → α, (∏ i, p i (S i)) * log ((∏ i, p i (S i))/(∏ i, q (S i))) =
      ∑ i, klDiv (p i) q := by
  calc
    _ = ∑ S : Fin L → α, ∑ j, (∏ i, p i (S i)) * log (p j (S j) / q (S j)) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.mul_sum]
      by_cases hw : ∏ i, p i (S i) = 0
      · rw [hw, zero_mul, zero_mul]
      have hp' := Finset.prod_ne_zero_iff.mp hw
      rw [← Finset.prod_div_distrib, Real.log_prod]
      intro i hi
      have hpos := lt_of_le_of_ne (hp₀ i (S i)) (hp' i hi).symm
      exact (div_pos hpos (hq i _ hpos)).ne'
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => marginal_sum p hp j fun a => log (p j a / q a)

theorem prop_2_4_coding_barrier_proof {α : Type*} [Fintype α] {L : ℕ}
    (P_coding : Fin 3 → α → ℝ) (P_intron : α → ℝ) (φ₀ : Fin 3)
    (Δ_frame : Fin 3 → ℝ) (Δ_prior : ℝ)
    (hP_nonneg : ∀ φ a, 0 ≤ P_coding φ a)
    (hP_sum : ∀ φ, ∑ a : α, P_coding φ a = 1)
    (hQ_pos : ∀ a, 0 < P_intron a) :
    expectedExonSkipDeficit L P_coding P_intron φ₀ Δ_frame Δ_prior =
      (∑ j : Fin L, klDiv (P_coding (phaseAt φ₀ j.val)) P_intron) +
        Δ_frame ⟨L % 3, Nat.mod_lt L (Nat.succ_pos 2)⟩ + Δ_prior := by
  let p (j : Fin L) := P_coding (phaseAt φ₀ j.val)
  have hp (j : Fin L) : ∑ a, p j a = 1 := hP_sum _
  have total : ∑ S : Fin L → α, periodicSeqProb P_coding φ₀ S = 1 := by
    change ∑ S : Fin L → α, (∏ j, p j (S j)) = 1
    rw [← Fintype.prod_sum (κ := fun _ : Fin L => α) p]
    simp [hp]
  have support (i : Fin L) (a : α) (_ : 0 < p i a) : 0 < P_intron a := hQ_pos a
  unfold expectedExonSkipDeficit exonSkipDeficit
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
  rw [show (∑ S : Fin L → α, periodicSeqProb P_coding φ₀ S *
      log (periodicSeqProb P_coding φ₀ S / intronSeqProb P_intron S)) =
        ∑ j, klDiv (p j) P_intron from product_log_sum p hp P_intron
          (fun _ => hP_nonneg _) support]

theorem prop_2_4_kl_nonneg_proof {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP_nonneg : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hQ_pos : ∀ a, 0 < Q a) (hQ_sum : ∑ a : α, Q a = 1) :
    0 ≤ klDiv P Q := by
  have term (a : α) : P a - Q a ≤ P a * log (P a / Q a) := by
    rcases (hP_nonneg a).eq_or_lt with ha|ha
    · rw [← ha, zero_mul]
      linarith [hQ_pos a]
    · have h := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos ha (hQ_pos a))) ha.le
      rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at h
      exact h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => term a)
  rwa [Finset.sum_sub_distrib, hP_sum, hQ_sum, sub_self] at h

end IntronBracket

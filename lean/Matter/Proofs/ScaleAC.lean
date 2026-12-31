-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem scale_line_ac {a b c d : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ}
    (h : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun y => g ((y-d)/c)) (d+a*c) (d+b*c) := by
  have hcomp : IntervalIntegrable (fun y => deriv g ((y-d)/c)) volume (d+a*c) (d+b*c) := by
    have hi := (h.intervalIntegrable_deriv.comp_mul_right (c := c⁻¹)).comp_sub_right d
    simpa only [div_inv_eq_mul,← div_eq_mul_inv,add_comm d] using hi
  let P := fun y => ∫ z in d+a*c..y, deriv g ((z-d)/c)
  have hP : AbsolutelyContinuousOnInterval P (d+a*c) (d+b*c) :=
    hcomp.absolutelyContinuousOnInterval_intervalIntegral (c := d+a*c) (by simp)
  have hl : LipschitzWith 1 (fun z : ℝ => z + g a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  have hu : AbsolutelyContinuousOnInterval (fun y => c⁻¹ * P y + g a) (d+a*c) (d+b*c) :=
    hl.comp_absolutelyContinuousOnInterval (hP.const_mul c⁻¹)
  refine hu.congr ?_
  intro y hy
  have hm : (y-d)/c ∈ uIcc a b := by
    rcases lt_or_gt_of_ne hc with hc|hc
    · simp only [mem_uIcc,div_le_iff_of_neg hc,le_div_iff_of_neg hc] at hy ⊢
      rcases hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact .inr ⟨by linarith,by linarith⟩
      · exact .inl ⟨by linarith,by linarith⟩
    · simp only [mem_uIcc,div_le_iff₀ hc,le_div_iff₀ hc] at hy ⊢
      rcases hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact .inl ⟨by linarith,by linarith⟩
      · exact .inr ⟨by linarith,by linarith⟩
  change c⁻¹ * P y + g a = _
  unfold P
  rw [intervalIntegral.integral_comp_sub_right (fun z => deriv g (z/c)),
    intervalIntegral.integral_comp_div _ hc,add_sub_cancel_left,mul_div_cancel_right₀ _ hc,
    (h.mono (uIcc_subset_uIcc_left hm)).integral_deriv_eq_sub,smul_eq_mul,
    inv_mul_cancel_left₀ hc,sub_add_cancel]

end Matter
end

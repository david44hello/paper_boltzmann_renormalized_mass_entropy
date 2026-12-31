-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Global admissible C¹ extension of a logarithmic renormalization. -/
theorem log_extension : ∃ β : ℝ → ℝ, Allowed β ∧
    (∀ s, 0 ≤ s → β s = Real.log (1+s)) ∧
    (∀ s, 0 ≤ s → deriv β s = (1+s)⁻¹) := by
  let g := fun z : ℝ => (1 + max z 0)⁻¹
  have hc : Continuous g := by
    unfold g
    exact (continuous_const.add (continuous_id.max continuous_const)).inv₀
      (fun x => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _)))
  let β := fun s => ∫ z in (0:ℝ)..s, g z
  have hd (s) : HasDerivAt β (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv β = g := funext fun s => (hd s).deriv
  have hβ (s : ℝ) (hs : 0 ≤ s) : deriv β s = (1+s)⁻¹ := by
    rw [he]
    simp [g,max_eq_left hs]
  refine ⟨β,⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he.symm ▸ hc⟩,
    1,fun s hs => ?_⟩,?_,hβ⟩
  · rw [hβ s hs,abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity)]
  intro s hs
  have h0 : (0 : ℝ) ∉ uIcc 1 (1+s) := by
    rw [uIcc_of_le (by linarith)]
    simp
  calc
    β s = ∫ z in (0:ℝ)..s, (z+1)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hs] at hz
      simp [g,max_eq_left hz.1,add_comm]
    _ = ∫ z in (0:ℝ)+1..s+1, z⁻¹ :=
      intervalIntegral.integral_comp_add_right (fun z => z⁻¹) 1
    _ = _ := by rw [zero_add,add_comm s,integral_inv h0,div_one]

end Matter
end

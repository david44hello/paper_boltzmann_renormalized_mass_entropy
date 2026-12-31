-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem blur_scale {g : Gas} (r : ℝ) (hr : 0 < r) (x : V) :
    (∫ y : V, weight 1 y * g (x - r • y)) = r⁻¹^3 * blur r g x := by
  let F (y : V) := g (x-y) * weight r y
  have hs : (∫ y, F y) = blur r g x := by
    have h := integral_sub_left_eq_self (fun y => g y * weight r (x-y)) (volume : Measure V) x
    simpa [F,blur] using h
  have ht := Measure.integral_comp_smul_of_nonneg (volume : Measure V) F r (hR := hr.le)
  rw [hs] at ht
  simpa [F,weight, inv_smul_smul₀ hr.ne', V, mul_comm] using ht
end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem negative_bound (r y : ℝ) (hr : 0 ≤ r) (hy : 0 ≤ y) :
    max 0 (-(r * Real.log r)) ≤ r*y + 2*Real.exp (-y/2) := by
  refine max_le (by positivity) ?_
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp only [zero_mul, neg_zero, zero_add]
    positivity
  · have h := Real.add_one_le_exp (-y - Real.log r)
    rw [Real.exp_sub, Real.exp_log hpos] at h
    have h₁ := (le_div_iff₀ hpos).mp h
    have h₂ : Real.exp (-y) ≤ Real.exp (-y / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith only [hr, h₁, h₂, Real.exp_pos (-y / 2)]

theorem defined_of_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g y : X → ℝ) (hi : Integrable g μ)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hy : ∀ᵐ x ∂μ, 0 ≤ y x)
    (hm : Integrable (fun x => g x * y x) μ)
    (hG : Integrable (fun x => Real.exp (-y x / 2)) μ) :
    DefinedH μ (fun x => g x * Real.log (g x)) := by
  unfold DefinedH
  have hc : Continuous (fun t : ℝ => max 0 (-(t * Real.log t))) :=
    continuous_const.max Real.continuous_mul_log.neg
  refine (hm.add (hG.const_mul (2 : ℝ))).mono' ?_ ?_
  · exact hc.comp_aestronglyMeasurable hi.aestronglyMeasurable
  · filter_upwards [hg, hy] with x hx hyx
    change ‖max (0 : ℝ) (-(g x * Real.log (g x)))‖ ≤
      g x * y x + 2 * Real.exp (-y x / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact negative_bound (g x) (y x) hx hyx

end Matter
end

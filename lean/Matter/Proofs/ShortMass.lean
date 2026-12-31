-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem light_segments {a b : ℝ} (ρ : ℝ → ℝ) (hr : IntegrableOn ρ (Icc a b))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x < r →
      (∫ z in Icc x y, ρ z) ≤ δ := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (intervalIntegral.continuousOn_primitive_Icc hr)
  obtain ⟨r,hp,hh⟩ := Metric.uniformContinuousOn_iff.mp hu δ hd
  refine ⟨r,hp,?_⟩
  intro x y ha hxy hb hl
  have hx : x ∈ Icc a b := ⟨ha,hxy.trans hb⟩
  have hy : y ∈ Icc a b := ⟨ha.trans hxy,hb⟩
  have he := hh y hy x hx (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)])
  rw [Real.dist_eq, abs_lt] at he
  have heq := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hr.mono_set (Icc_subset_Icc le_rfl hx.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hr.mono_set (Icc_subset_Icc ha hb)))
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hxy,
      intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at heq
  linarith [he.2]

end Matter
end

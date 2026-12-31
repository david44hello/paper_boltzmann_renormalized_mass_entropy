-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem bounded_slice {g : State} (hm : AEMeasurable g) :
    LocallyIntegrable (fun p => Real.arctan (g p)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  refine (integrableOn_const hK.measure_lt_top.ne (C := Real.pi/2)).mono'
    (Real.continuous_arctan.comp_aestronglyMeasurable hm.aestronglyMeasurable.restrict) ?_
  exact ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩)

theorem advect_int {T : ℝ} {G : SpaceTime → ℝ}
    (hm : AEMeasurable G (timePhase .whole 0 T))
    {φ : State} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun z => Real.arctan (G z) * advect φ z) (timePhase .whole 0 T) := by
  let S := (fun z : SpaceTime => (z.1, trav z.1 z.2)) '' (Icc (0:ℝ) T ×ˢ tsupport φ)
  have hS : IsCompact S := (isCompact_Icc.prod hs).image (by unfold trav; fun_prop)
  have he : timePhase .whole 0 T = (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) := by
    change (volume.restrict (Icc 0 T)).prod (volume : Measure Phase) =
      ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [he] at hm ⊢
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have hf : Continuous (advect φ) := hc.comp (by unfold trav; fun_prop)
  have hi : Integrable (S.indicator (fun _ => (Real.pi/2)*C)) volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine hi.integrableOn.mono'
    ((Real.continuous_arctan.comp_aestronglyMeasurable hm.aestronglyMeasurable).mul
      hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
  by_cases h : z ∈ S
  · rw [indicator_of_mem h, norm_mul]
    exact mul_le_mul ((Real.norm_eq_abs _).trans_le (abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩))
      (hC _) (norm_nonneg _) (by positivity)
  · have h0 : advect φ z = 0 := by
      by_contra hn
      apply h
      refine ⟨(z.1,trav (-z.1) z.2), ⟨hz.1, subset_closure hn⟩, ?_⟩
      simp [trav]
    simp [h0,h]
end Matter
end

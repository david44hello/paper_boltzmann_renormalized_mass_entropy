-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem uniform_of_steady {Ω : Region} {F : Trajectory} (hs : Steady F)
    (he : totalEnergy Ω (F 0) ≠ ⊤) : EBound Ω F univ := by
  refine ⟨(totalEnergy Ω (F 0)).toReal, ?_⟩
  intro t _
  rw [ENNReal.ofReal_toReal he]
  have ht : F t =ᵐ[(volume : Measure V).prod (volume : Measure V)] F 0 := hs t
  have h : F t =ᵐ[phase Ω] F 0 := by
    cases Ω with
    | whole => exact ht
    | box d =>
      have hr : F t =ᵐ[((volume : Measure V).prod (volume : Measure V)).restrict
          (cube ×ˢ (univ : Set V))] F 0 := ae_restrict_of_ae ht
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hr
      exact hr
  apply le_of_eq
  unfold totalEnergy
  apply lintegral_congr_ae
  filter_upwards [h] with p hp
  rw [hp]

theorem one_cutoff : AngularCutoff (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, ?_, ?_⟩
  · exact continuous_const.integrableOn_Icc
  · rw [setIntegral_const, smul_eq_mul, mul_one]
    change 0 < (volume (Icc (-1 : ℝ) 1)).toReal
    rw [Real.volume_Icc, ENNReal.toReal_ofReal] <;> norm_num

end Matter
end

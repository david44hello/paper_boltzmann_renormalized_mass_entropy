-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem deficit_interval {R : ℝ → ℝ} {s t B m κ D : ℝ} (ht : s ≤ t)
    (hk : 0 < κ) (h : IntegrableOn R (Icc s t))
    (hd : -2 * D ≤ ∫ x in Icc s t, R x) :
    IntegrableOn (fun x => 2/κ * (B*m^2 - R x)) (Icc s t) ∧
    (∫ x in Icc s t, 2/κ * (B*m^2 - R x)) ≤
      2/κ * ((t-s)*(B*m^2)+2*D) := by
  have hc : IntegrableOn (fun _ : ℝ => B*m^2) (Icc s t) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hv : (volume : Measure ℝ).real (Icc s t) = t - s := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  unfold IntegrableOn at hc h
  constructor
  · exact (hc.sub h).const_mul (2 / κ)
  · rw [integral_const_mul, integral_sub hc h, setIntegral_const, smul_eq_mul, hv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hd]
end Matter
end

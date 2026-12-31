-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance
public import Matter.Proofs.PositivePost

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem density_transfer {g f : Gas} (he : g =ᵐ[volume] f)
    (R : ℝ) :
    (∫⁻ v in {v | R ≤ g v}, ENNReal.ofReal (logDensity g v)) =
      (∫⁻ v in {v | R ≤ f v}, ENNReal.ofReal (logDensity f v)) ∧
    dissipation hard g = dissipation hard f := by
  constructor
  · have hs : {v | R ≤ g v} =ᵐ[volume] {v | R ≤ f v} := by
      filter_upwards [he] with v hv
      simp [hv]
    rw [Measure.restrict_congr_set hs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with v hv
    simp [logDensity,hv]
  · unfold dissipation
    congr 1
    apply lintegral_congr_ae
    filter_upwards [post_eventual (fun v => g v = f v) he] with v hv
    apply lintegral_congr_ae
    filter_upwards [hv] with w hw
    apply lintegral_congr_ae
    filter_upwards [hw] with σ h
    simp only [h.1,h.2.1,h.2.2.1,h.2.2.2]
end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance
public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem bad_volume {ε : ℝ} {S : Set V} (hS : MeasurableSet S) (v : V)
    (h : ∀ σ, volume {w | mid v w σ ∧ child ε v w σ ∈ S} ≤ (8:ℝ≥0∞)^3 * volume S) :
    partnerMeasure (badPost ε S v) ≤ (8:ℝ≥0∞)^3 * volume S := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hm : MeasurableSet (badPost ε S v) := by
    exact (measurableSet_le (show Measurable (fun p : PartnerSpace =>
      |project (v-p.1) p.2|) by unfold project; fun_prop) measurable_const).inter
      (hS.preimage (show Measurable (fun p : PartnerSpace => child ε v p.1 p.2)
        by unfold child; fun_prop))
  rw [partnerMeasure,Measure.prod_apply_symm hm]
  apply le_trans (b := ∫⁻ _σ : Direction, (8:ℝ≥0∞)^3 * volume S ∂angular)
  · exact lintegral_mono h
  · simp
end Matter
end

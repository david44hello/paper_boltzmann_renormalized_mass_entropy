-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverIdentity

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {T : ℝ}

/-- After removal of the origin atom, the energy distribution is absolutely
continuous with respect to the pushforward of volume at every time. -/
theorem energy_ac (h : Family κ g J μ) (ht : 0 ≤ T) :
    (μ T).map e ≪ (volume : Measure V).map e := by
  haveI := h.np ht
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hS
  have hh := history_null h T hs hS
  have h3 := leg_null κ role₃ hs (hh.mono fun x hx => hx.1)
  have h4 := leg_null κ role₄ hs (hh.mono fun x hx => hx.2)
  have h0 : moment (law g) S = 0 := by
    rw [Measure.map_apply e_cont.measurable hs] at hS
    rw [moment,Measure.map_apply e_cont.measurable hs]
    exact (withDensity_absolutelyContinuous _ _)
      ((withDensity_absolutelyContinuous _ _) hS)
  have he := congrArg (fun ν : Measure ℝ => ν S) (energy_identity h ht)
  simp only [input,output, Measure.add_apply,h0,h3,h4,add_zero,add_eq_zero] at he
  have hz : moment (μ T) S = 0 := he.1.1
  rw [moment,Measure.map_apply e_cont.measurable hs] at hz
  rw [Measure.map_apply e_cont.measurable hs]
  refine withDensity_absolutelyContinuous' e_cont.measurable.ennreal_ofReal.aemeasurable ?_ hz
  filter_upwards [(μ T).ae_ne 0] with v hv
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hv))).ne'

end Recover

end Matter
end

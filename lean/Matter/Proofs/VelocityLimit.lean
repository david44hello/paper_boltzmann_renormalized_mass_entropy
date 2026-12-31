-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free
public import Matter.Proofs.Translate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem boost_norm_tendsto {Ω : Region} {g : State} (hi : Integrable g (phase Ω)) :
    Tendsto (fun a : V => ∫⁻ p, ‖g (boost a p) - g p‖ₑ ∂phase Ω) (𝓝 0) (𝓝 0) := by
  have hp (a : V) : MeasurePreserving (boost a) (phase Ω) (phase Ω) := by
    let : SFinite (space Ω) := by cases Ω <;> simp only [space] <;> infer_instance
    exact (MeasurePreserving.id (space Ω)).prod (measurePreserving_add_right volume a)
  have hs : IsLocallyFiniteMeasure (phase Ω) := by
    cases Ω <;> simp only [phase,space] <;> infer_instance
  exact translate_limit hi boost (by unfold Function.uncurry boost; fun_prop)
    (fun p => by simp [boost]) hp
end Matter
end

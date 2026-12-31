-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple
public import Matter.Proofs.Translate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem gas_shift {g : Gas} (hi : Integrable g) :
    Tendsto (fun a : V => ∫ x, |g (x-a) - g x|) (𝓝 0) (𝓝 0) := by
  have hp (a : V) : MeasurePreserving (fun x : V => x-a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure V) (-a)
  have ht := translate_limit hi (fun a x => x-a) (by unfold Function.uncurry; fun_prop)
    (fun x => by simp) hp
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun a => ?_)
  have hm : AEStronglyMeasurable (fun x => g (x-a)-g x) volume :=
    ((hp a).integrable_comp_of_integrable hi).1.sub hi.1
  dsimp only [Function.comp_apply]
  rw [← integral_norm_eq_lintegral_eNorm hm]
  simp only [Real.norm_eq_abs]
end Matter
end

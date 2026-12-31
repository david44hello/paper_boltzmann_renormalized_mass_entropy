-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple
public import Matter.Proofs.Travel

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem rotate_preserve (R : Rotation) :
    MeasurePreserving (rotatePair R) volume volume ∧ MeasurableEmbedding (rotatePair R) := by
  have hs : MeasurePreserving Prod.swap (volume : Measure Phase) volume :=
    Measure.measurePreserving_swap
  have hh (t : ℝ) : MeasurePreserving
      (fun p : Phase => (p.1,p.2 + t • p.1)) volume volume := hs.comp ((trav_preserve t).comp hs)
  have hr : MeasurePreserving (fun p : Phase => (p.1,R p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure V)).prod R.measurePreserving
  have hinv (U : Rotation) (p : Phase) : rotatePair U.symm (rotatePair U p) = p := by
    have h₁ : (rotatePair U p).1 + (rotatePair U p).2 = p.1 + p.2 := by
      simp only [rotatePair]; module
    have h₂ : (rotatePair U p).1 - (rotatePair U p).2 = U (p.1-p.2) := by
      simp only [rotatePair]; module
    generalize rotatePair U p = q at h₁ h₂ ⊢
    apply Prod.ext <;> simp only [rotatePair, h₁,h₂,U.symm_apply_apply] <;> module
  constructor
  · have hp := (hh 1).comp ((trav_preserve (-(2:ℝ)⁻¹)).comp
      (hr.comp ((trav_preserve (2:ℝ)⁻¹).comp (hh (-1)))))
    convert! hp using 1
    ext1 p
    apply Prod.ext <;> simp only [Function.comp_apply,rotatePair,trav,map_add,map_smul,map_sub] <;> module
  · let E : Phase ≃ₜ Phase :=
      { toFun := rotatePair R
        invFun := rotatePair R.symm
        left_inv := hinv R
        right_inv := hinv R.symm
        continuous_toFun := by unfold rotatePair; fun_prop
        continuous_invFun := by unfold rotatePair; fun_prop }
    exact E.measurableEmbedding
end Matter
end

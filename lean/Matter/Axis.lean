-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The first coordinate and the two inactive coordinates in the lift. -/
def splitAxes : V ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

lemma splitAxes_apply (x : V) : splitAxes x = (x 0, x 1, x 2) := rfl

lemma splitAxes_preserve : MeasurePreserving splitAxes volume volume := by
  have h₁ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₂ : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact (h₂.comp h₁).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

end Matter
end

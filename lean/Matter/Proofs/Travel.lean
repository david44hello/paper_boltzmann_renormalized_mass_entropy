-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem trav_preserve (t : ℝ) : MeasurePreserving (trav t) volume volume := by
  have hs : MeasurePreserving Prod.swap (volume : Measure Phase) volume :=
    Measure.measurePreserving_swap
  have h : MeasurePreserving (fun p : Phase => (p.1, p.2 + t • p.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure V)).skew_product
      (g := fun v x => x + t • v) (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun v => (measurePreserving_add_right volume (t • v)).map_eq)
  exact hs.comp (h.comp hs)

theorem trav_embedding (t : ℝ) : MeasurableEmbedding (trav t) := by
  let e : Phase ≃ₜ Phase :=
    { toFun := trav t
      invFun := trav (-t)
      left_inv := fun p => by simp [trav]
      right_inv := fun p => by simp [trav]
      continuous_toFun := by unfold trav; fun_prop
      continuous_invFun := by unfold trav; fun_prop }
  exact e.measurableEmbedding
end Matter
end

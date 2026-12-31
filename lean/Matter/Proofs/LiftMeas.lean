-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem lift_measurable {g : State} (hp : latticePeriodic g)
    (hi : Integrable g (phase (.box 3)))
    (hc : (⋃ k : Lattice, (drift (grid k)) ⁻¹' (cube ×ˢ (univ : Set V))) = univ) :
    AEMeasurable g := by
  have hm : MeasurableSet cube := by
    unfold cube
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (show Measurable (fun x : V => x i) by
      fun_prop) measurableSet_Ico
  have he : phase (.box 3) = (volume : Measure Phase).restrict (cube ×ˢ univ) := by
    change (volume.restrict cube).prod volume =
      ((volume : Measure V).prod volume).restrict _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he] at hi
  rw [← Measure.restrict_univ (μ := (volume : Measure Phase)),← hc]
  apply AEMeasurable.iUnion
  intro k
  have hd : MeasurePreserving (drift (grid k)) volume volume :=
    (measurePreserving_add_right volume (grid k)).prod (MeasurePreserving.id volume)
  have hs := hd.restrict_preimage (hm.prod (MeasurableSet.univ : MeasurableSet (univ : Set V)))
  exact (hi.aemeasurable.comp_quasiMeasurePreserving hs.quasiMeasurePreserving).congr
    (ae_mono Measure.restrict_le_self (hp k))
end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Levels
public import Matter.Proofs.RateMeas

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem full_count_number {T : ℝ} {F : Trajectory}
    (sol : Solution circle hard (Icc 0 T) F) :
    number circle hard F 0 T =
      ∫⁻ t in Icc 0 T, ∫⁻ x, fullCount (slice (F t) x) ∂space circle := by
  have : SFinite (space circle) := by
    change SFinite ((volume : Measure V).restrict cube)
    infer_instance
  have : SFinite (phase circle) := by unfold phase; infer_instance
  have hm := (rate_measurable sol (s := 0) (t := T) le_rfl le_rfl).2 false
  let R := eventRate hard F false
  have he : R =ᵐ[(volume.restrict (Icc 0 T)).prod (phase circle)] hm.mk R := hm.ae_eq_mk
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
  have hs : AEMeasurable (fun p => R (t,p)) (phase circle) :=
    (hm.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (EventuallyEq.symm ht)
  exact lintegral_prod _ hs
end Matter
end

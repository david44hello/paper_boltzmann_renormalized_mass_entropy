-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.RateMeas

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem equiv_from_slices {T : ℝ} {f g : SpaceTime → ℝ}
    (hf : AEMeasurable f (timePhase .whole 0 T)) (hg : AEMeasurable g (timePhase .whole 0 T))
    (h : ∀ᵐ u ∂volume.restrict (Icc 0 T), ∀ᵐ p : Phase, f (u,p) = g (u,p)) :
    f =ᵐ[timePhase .whole 0 T] g := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hf' : f =ᵐ[μ.prod (volume : Measure Phase)] hf.mk f := hf.ae_eq_mk
  have hg' : g =ᵐ[μ.prod (volume : Measure Phase)] hg.mk g := hg.ae_eq_mk
  refine hf'.trans (EventuallyEq.trans ?_ hg'.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2
  filter_upwards [Measure.ae_ae_of_ae_prod hf', Measure.ae_ae_of_ae_prod hg', h] with u hu hu' hh
  filter_upwards [hu, hu', hh] with p hp hp' heq
  exact hp.symm.trans (heq.trans hp')

private theorem shift_preserve (T : ℝ) (a : V) :
    MeasurePreserving (shift a) (timePhase .whole 0 T) (timePhase .whole 0 T) := by
  have he : timePhase .whole 0 T =
      (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) := by
    change (volume.restrict (Icc 0 T)).prod (volume : Measure Phase) =
      ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  have hm : MeasurePreserving (shift a) volume volume := by
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((measurePreserving_add_right (volume : Measure V) a).prod
        (MeasurePreserving.id (volume : Measure V)))
  have hh := hm.restrict_preimage
    (measurableSet_Icc.prod MeasurableSet.univ : MeasurableSet (Icc (0:ℝ) T ×ˢ (univ : Set Phase)))
  have heq : shift a ⁻¹' (Icc (0:ℝ) T ×ˢ (univ : Set Phase)) =
      Icc 0 T ×ˢ (univ : Set Phase) := by ext z; simp [shift]
  rwa [heq] at hh

theorem periodic_slices {T : ℝ} {H : SpaceTime → ℝ}
    (hm : AEMeasurable H (volume.restrict (Icc 0 T ×ˢ univ)))
    (hh : ∀ k u, u ∈ Icc 0 T → ∀ᵐ p : Phase, H (shift (move k) (u,p)) = H (u,p)) :
    periodicOn T H := by
  intro k
  have he : timePhase .whole 0 T =
      (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) := by
    change (volume.restrict (Icc 0 T)).prod (volume : Measure Phase) =
      ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [← he] at hm
  have hf := hm.comp_quasiMeasurePreserving (shift_preserve T (move k)).quasiMeasurePreserving
  have hle : timePhase (.box 3) 0 T ≤ timePhase .whole 0 T := by
    rw [he]
    exact timePhase_le le_rfl le_rfl
  refine ae_mono hle (equiv_from_slices hf hm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact hh k u hu

theorem q_measurable_whole {Ω : Region} {T : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) :
    AEMeasurable (qRate B F) (volume.restrict (Icc 0 T ×ˢ univ)) := by
  have hi (k : Bool) : AEMeasurable (eventRate B F k) (volume.restrict (Icc 0 T ×ˢ univ)) :=
    localRate_measurable (sol.rates k) sol.measurable.aemeasurable (density_nonneg_ae sol)
  exact (hi true).ennreal_toReal.sub (hi false).ennreal_toReal

end Matter
end

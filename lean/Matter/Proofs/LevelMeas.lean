-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Levels
public import Matter.Proofs.BorelTrajectory

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem lower_meas {T : ℝ} {F : Trajectory} (sol : Solution circle hard (Icc 0 T) F)
    (J : ℤ) :
    AEMeasurable (fun t => ∫⁻ x, lowerCount (slice (F t) x) J ∂space circle)
      (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      AEMeasurable (fun x => lowerCount (slice (F t) x) J) (space circle) := by
  classical
  have : SFinite (space circle) := by
    change SFinite ((volume : Measure V).restrict cube)
    infer_instance
  let G : Trajectory := Function.curry (sol.measurable.mk (Function.uncurry F))
  have hg : Measurable (Function.uncurry G) := sol.measurable.stronglyMeasurable_mk.measurable
  have hrep : ∀ᵐ z : ℝ × Phase ∂(volume.restrict (Icc 0 T)).prod (volume : Measure Phase),
      F z.1 z.2 = G z.1 z.2 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Phase)), Measure.prod_restrict]
    exact sol.measurable.ae_eq_mk
  have he : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (fun x => lowerCount (slice (G t) x) J) =ᵐ[space circle]
        (fun x => lowerCount (slice (F t) x) J) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrep] with t ht
    change ∀ᵐ p ∂(volume : Measure V).prod (volume : Measure V), F t p = G t p at ht
    apply ae_restrict_of_ae
    filter_upwards [Measure.ae_ae_of_ae_prod ht] with x hx
    apply lintegral_congr_ae
    filter_upwards [hx] with v hv
    apply lintegral_congr_ae
    filter_upwards [hx] with w hw
    simp only [below, slice, hv, hw]
    congr 1 <;> exact Subsingleton.elim _ _
  have hi : Measurable (fun z : ((ℝ × V) × V) × V =>
      if below J (slice (G z.1.1.1) z.1.1.2) z.1.2 ∧ below J (slice (G z.1.1.1) z.1.1.2) z.2 then
      ENNReal.ofReal (|z.1.2 0 - z.2 0| * (G z.1.1.1 (z.1.1.2,z.1.2) * G z.1.1.1 (z.1.1.2,z.2)))
      else 0) := by
    have hv : Measurable (fun z : ((ℝ × V) × V) × V => G z.1.1.1 (z.1.1.2,z.1.2)) :=
      hg.comp (show Measurable (fun z : ((ℝ × V) × V) × V => (z.1.1.1,z.1.1.2,z.1.2)) by fun_prop)
    have hw : Measurable (fun z : ((ℝ × V) × V) × V => G z.1.1.1 (z.1.1.2,z.2)) :=
      hg.comp (show Measurable (fun z : ((ℝ × V) × V) × V => (z.1.1.1,z.1.1.2,z.2)) by fun_prop)
    have ha : Measurable (fun z : ((ℝ × V) × V) × V => (1+‖z.1.2‖) ^ (9/2:ℝ)) := by fun_prop
    have hb : Measurable (fun z : ((ℝ × V) × V) × V => (1+‖z.2‖) ^ (9/2:ℝ)) := by fun_prop
    have hc : Measurable (fun z : ((ℝ × V) × V) × V => |z.1.2 0 - z.2 0|) := by fun_prop
    have hv' : MeasurableSet {z : ((ℝ × V) × V) × V | below J (slice (G z.1.1.1) z.1.1.2) z.1.2} :=
      measurableSet_le (ha.mul hv) measurable_const
    have hw' : MeasurableSet {z : ((ℝ × V) × V) × V | below J (slice (G z.1.1.1) z.1.1.2) z.2} :=
      measurableSet_le (hb.mul hw) measurable_const
    exact Measurable.ite (hv'.inter hw') (hc.mul (hv.mul hw)).ennreal_ofReal measurable_const
  have hw : Measurable (fun z : (ℝ × V) × V => ∫⁻ w : V,
      if below J (slice (G z.1.1) z.1.2) z.2 ∧ below J (slice (G z.1.1) z.1.2) w then
      ENNReal.ofReal (|z.2 0 - w 0| * (G z.1.1 (z.1.2,z.2) * G z.1.1 (z.1.2,w)))
      else 0) := hi.lintegral_prod_right'
  have hx : Measurable (fun z : ℝ × V => lowerCount (slice (G z.1) z.2) J) :=
    hw.lintegral_prod_right'
  have ho : Measurable (fun t => ∫⁻ x, lowerCount (slice (G t) x) J ∂space circle) :=
    hx.lintegral_prod_right'
  exact ⟨ho.aemeasurable.congr (he.mono fun _ ht => lintegral_congr_ae ht),
    he.mono fun _ ht => (hx.comp measurable_prodMk_left).aemeasurable.congr ht⟩
end Matter
end

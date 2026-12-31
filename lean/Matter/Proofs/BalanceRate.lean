-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Measurable
public import Matter.Proofs.RateMeas
public import Matter.Proofs.LiftShift
public import Matter.Proofs.CutSlice

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Detailed balance only concerns positive collision weights. The
nonpositive weights make no contribution to either nonnegative rate. -/
theorem detailed_rates {B : Kernel} {g : Gas} (hd : Detailed B g)
    (hp : ∀ᵐ v, 0 ≤ g v) : ∀ᵐ v, Q B g v = 0 := by
  filter_upwards [hd,post_nonnegative g hp] with v hv hv'
  apply sub_eq_zero.mpr
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [hv,hv'] with w hw hw'
  apply lintegral_congr_ae
  filter_upwards [hw,hw'] with σ hσ hp'
  by_cases hB : 0 < B v w σ
  · simp only [Bool.false_eq_true, ↓reduceIte, hσ hB]
  · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hB) hp'.1),
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hB) hp'.2)]

theorem nested_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {f : X × Y → ℝ} (hm : AEMeasurable f (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x,y) = 0) :
    ∀ᵐ p ∂μ.prod ν, f p = 0 := by
  have he := hm.ae_eq_mk
  have hh : ∀ᵐ p ∂μ.prod ν, hm.mk f p = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.measurable_mk measurable_const)).2
    filter_upwards [h,Measure.ae_ae_of_ae_prod he] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    exact hy'.symm.trans hy
  exact he.trans hh

private theorem measurable_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X × Y → ℝ}
    (h : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEMeasurable (fun y => f (x,y)) ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.ae_eq_mk] with x hx
  exact ⟨fun y => h.mk f (x,y),h.measurable_mk.comp (measurable_const.prodMk measurable_id),hx⟩

private theorem zero_three {Ω : Region} {T : ℝ} {f : SpaceTime → ℝ}
    (hm : AEMeasurable f (timePhase Ω 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space Ω, ∀ᵐ v, f (t,x,v) = 0) :
    ∀ᵐ z ∂timePhase Ω 0 T, f z = 0 := by
  let : SFinite (phase Ω) := by cases Ω <;> simp only [phase, space] <;> infer_instance
  apply nested_zero hm
  filter_upwards [h,measurable_sections hm] with t ht ht'
  exact nested_zero ht' ht

private theorem transfer_zero {Ω : Region} {T : ℝ} {B : Kernel} {F : Trajectory}
    (R : Gas → Gas) (hr : ∀ g, Detailed B g → (∀ᵐ v, 0 ≤ g v) → ∀ᵐ v, R g v = 0)
    (hp : ∀ᵐ u ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space Ω, ∀ᵐ v : V, 0 ≤ F u (x,v))
    (hd : LocalBalance Ω B F T) :
    ∀ᵐ u ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space Ω, ∀ᵐ v : V,
      R (slice (F u) x) v = 0 := by
  filter_upwards [hd,hp] with u hu hu'
  filter_upwards [hu,hu'] with x hx hx'
  exact hr _ hx hx'

theorem detailed_q_rate {Ω : Region} {T : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F)
    (hd : LocalBalance Ω B F T) :
    ∀ᵐ z ∂timePhase Ω 0 T, qRate B F z = 0 := by
  exact zero_three (f := qRate B F) ((q_measurable_whole sol).mono_measure
    (timePhase_le (Ω := Ω) (T := T) le_rfl le_rfl))
    (transfer_zero (Q B) (fun _ => detailed_rates) (slice_nonnegative sol le_rfl le_rfl) hd)

end Matter
end

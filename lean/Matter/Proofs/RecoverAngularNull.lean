-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverEnergyNull
public import Matter.Proofs.RecoverIsotropic
public import Matter.Proofs.AngleBand

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

private theorem proj_null {v : V} (hv : v ≠ 0) {S : Set ℝ} (hs : MeasurableSet S)
    (h : volume (S ∩ Ici 0) = 0) (a b : ℝ) (hb : b ≠ 0) :
    ∀ᵐ σ ∂angular, a + b * project v σ ∉ S ∩ Ici 0 := by
  let L := fun t => a + b*t
  let T := L ⁻¹' (S ∩ Ici 0)
  have hT : MeasurableSet T := (hs.inter measurableSet_Ici).preimage (by unfold L; fun_prop)
  have hh : volume T = 0 := affine_null hb h
  have hz : (angular.map (project v)) T = 0 := by
    have he : angular.map (project v) =
        ENNReal.ofReal (1/2:ℝ) • (volume.restrict (Ioo (-1:ℝ) 1)) := angular_marginal _ hv
    rw [he,Measure.smul_apply,Measure.restrict_apply hT,
      measure_mono_null inter_subset_left hh,smul_zero]
  have hm : Measurable (project v) := by unfold project; fun_prop
  exact ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.mp hz)

theorem avoid {v w : V} (h1 : v+w ≠ 0) (h2 : v-w ≠ 0) {S : Set ℝ}
    (hs : MeasurableSet S) (h : volume (S ∩ Ici 0) = 0) :
    ∀ᵐ σ ∂angular, e (left v w σ) ∉ S ∧ e (right v w σ) ∉ S := by
  let a := (‖v+w‖^2 + ‖v-w‖^2)/4
  let b := ‖v+w‖ * ‖v-w‖ / 2
  have hp := norm_pos_iff.mpr h1
  have hq := norm_pos_iff.mpr h2
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [proj_null h1 hs h a b hb.ne', proj_null h1 hs h a (-b) (neg_ne_zero.mpr hb.ne')]
    with σ hl hr
  have he : e (left v w σ) = a + b * project (v+w) σ := by
    unfold e left a b project
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
      mul_pow,norm_add_sq_real (v+w),scaled_radius hq, real_inner_smul_right]
    field_simp
    ring
  have he' : e (right v w σ) = a + -b * project (v+w) σ := by
    unfold e right a b project
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
      mul_pow,norm_sub_sq_real (v+w),scaled_radius hq, real_inner_smul_right]
    field_simp
    ring
  rw [← he] at hl
  rw [← he'] at hr
  exact ⟨fun ht => hl ⟨ht,e_nn _⟩,fun ht => hr ⟨ht,e_nn _⟩⟩

theorem gain_null {μ : Measure V} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {S : Set ℝ} (hs : MeasurableSet S) (h : (volume : Measure V).map e S = 0) :
    ∀ᵐ x ∂trials μ, e (v₃ x) ∉ S ∧ e (v₄ x) ∉ S := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hm : MeasurableSet {x : Triple | e (v₃ x) ∉ S ∧ e (v₄ x) ∉ S} :=
    (hs.preimage (e_cont.measurable.comp meas₃)).compl.inter
      (hs.preimage (e_cont.measurable.comp meas₄)).compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  have hn : MeasurableSet {p : Phase | p.1+p.2 ≠ 0 ∧ p.1-p.2 ≠ 0} :=
    ((measurableSet_singleton (0:V)).preimage (measurable_fst.add measurable_snd)).compl.inter
      ((measurableSet_singleton (0:V)).preimage (measurable_fst.sub measurable_snd)).compl
  have hgood : ∀ᵐ p ∂μ.prod μ, p.1+p.2 ≠ 0 ∧ p.1-p.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae hn).mpr
    refine ae_of_all _ fun v => ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (-v) : μ {-v} = 0),
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton v : μ {v} = 0)] with w hw hv
    exact ⟨fun he => hw (eq_neg_of_add_eq_zero_right he),sub_ne_zero.mpr (Ne.symm hv)⟩
  filter_upwards [hgood] with p hp
  exact avoid hp.1 hp.2 hs (energy_null hs h)

end Recover

end Matter
end

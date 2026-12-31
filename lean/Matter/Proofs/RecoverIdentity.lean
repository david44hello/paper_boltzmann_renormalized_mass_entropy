-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverEquality
public import Matter.Proofs.RecoverIntervals
public import Matter.Proofs.RecoverAngularNull

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {T : ℝ}

theorem energy_identity (h : Family κ g J μ) (ht : 0 ≤ T) :
    input κ (μ T) (history μ T) = output κ (law g) (history μ T) := by
  obtain ⟨hi,ho⟩ := finite_inputs h ht
  letI := hi
  letI := ho
  apply Measure.ext_of_Icc
  intro a b _
  have he := tendsto_nhds_unique
    ((cut_lim a b (input κ (μ T) (history μ T))).congr' (Eventually.of_forall
      (fun n => balance_moment h ht (cut_scale a b n) (cut_test a b n))))
    (cut_lim a b (output κ (law g) (history μ T)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem history_null (h : Family κ g J μ) (T : ℝ) {S : Set ℝ} (hs : MeasurableSet S)
    (hS : (volume : Measure V).map e S = 0) :
    ∀ᵐ x ∂history μ T, e (v₃ x) ∉ S ∧ e (v₄ x) ∉ S := by
  have hm : MeasurableSet {x : Triple | e (v₃ x) ∉ S ∧ e (v₄ x) ∉ S} :=
    (hs.preimage (e_cont.measurable.comp meas₃)).compl.inter
      (hs.preimage (e_cont.measurable.comp meas₄)).compl
  rw [ae_iff,history,Measure.bind_apply (show MeasurableSet {x : Triple | ¬(e (v₃ x) ∉ S ∧ e (v₄ x) ∉ S)} from hm.compl) h.meas_trials.aemeasurable]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  haveI := h.fin ht.1
  haveI := h.np ht.1
  rw [batches,frozen_eq ht.1]
  exact ae_iff.mp (gain_null hs hS)

theorem leg_null (κ : Model) {q : Triple → V} (hq : Role q)
    {D : Measure Triple} {S : Set ℝ} (hs : MeasurableSet S)
    (ha : ∀ᵐ x ∂D, e (q x) ∉ S) : leg κ D q S = 0 := by
  rw [leg,Measure.map_apply (e_cont.measurable.comp hq.meas) hs]
  exact withDensity_absolutelyContinuous _ _
    (measure_eq_zero_iff_ae_notMem.mpr (show ∀ᵐ x ∂D, x ∉ (e ∘ q) ⁻¹' S from ha))

end Recover

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxInitial

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

theorem energy_null {S : Set ℝ} (hs : MeasurableSet S) (h : (volume : Measure V).map e S = 0) :
    volume (S ∩ Ici 0) = 0 := by
  let f (r : ℝ) := S.indicator (fun _ => (1:ℝ)) (r^2)
  rw [Measure.map_apply e_cont.measurable hs] at h
  have hz : (fun v : V => f ‖v‖) =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with v hv
    exact indicator_of_notMem (show ‖v‖^2 ∉ S from hv) _
  have hi : Integrable (fun v : V => f ‖v‖) :=
    (integrable_zero _ _ _).congr hz.symm
  have hi' := (integrable_fun_norm_addHaar (volume : Measure V) (f := f)).mp hi
  have he := integral_fun_norm_addHaar (volume : Measure V) f
  rw [integral_congr_ae hz] at he
  simp only [Pi.zero_apply,integral_zero] at he
  have hp : 0 < (volume : Measure V).real (Metric.ball 0 1) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos _ ⟨_, Metric.mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  have hf : Module.finrank ℝ V = 3 := by simp [V]
  simp only [hf,show 3 - 1 = (2:ℕ) by decide,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat] at he hi'
  have he' : (∫ r in Ioi (0:ℝ), r^2 * f r) = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))).resolve_left hp.ne'
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun r => r^2 * f r) := by
    refine ae_of_all _ fun r => mul_nonneg (sq_nonneg _) ?_
    by_cases hr : r^2 ∈ S <;> simp [f,hr]
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi').mp he'
  let T := {r : ℝ | r^2 ∈ S} ∩ Ioi 0
  have hT : volume T = 0 := by
    have ht : MeasurableSet {r : ℝ | r^2 ∈ S} :=
      hs.preimage (by fun_prop : Measurable (fun r : ℝ => r^2))
    unfold T
    rw [← Measure.restrict_apply ht]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [ha,ae_restrict_mem measurableSet_Ioi] with r hr hp'
    change 0 < r at hp'
    intro hS
    change r^2 * f r = 0 at hr
    rw [show f r = 1 from indicator_of_mem hS _,mul_one] at hr
    exact (sq_pos_of_pos hp').ne' hr
  have hI := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure ℝ)
    (show DifferentiableOn ℝ (fun r : ℝ => r^2) T by fun_prop) hT
  refine measure_mono_null ?_ (measure_union_null hI (measure_singleton (0:ℝ)))
  intro z hz
  rcases (show 0 ≤ z from hz.2).eq_or_lt with h0|h0
  · exact Or.inr h0.symm
  exact Or.inl ⟨Real.sqrt z,⟨by simpa only [mem_ofPred_eq,Real.sq_sqrt h0.le] using hz.1,
    Real.sqrt_pos.mpr h0⟩,Real.sq_sqrt h0.le⟩

theorem affine_null {a b : ℝ} (hb : b ≠ 0) {S : Set ℝ} (hs : volume S = 0) :
    volume ((fun t : ℝ => a + b*t) ⁻¹' S) = 0 := by
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure ℝ) (show DifferentiableOn ℝ (fun z => (z-a)/b) S by fun_prop) hs)
  intro t ht
  exact ⟨a+b*t,ht,by dsimp; field_simp; ring⟩

end Recover

end Matter
end

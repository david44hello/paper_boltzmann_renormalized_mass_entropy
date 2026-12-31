-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem weight_bounded {W : Gas}
    (hd : ContDiff ℝ smoothOrder W) (hc : HasCompactSupport W) :
    ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C := by
  first
    | exact hc.exists_bound_of_continuous hd.continuous
    | exact hd.continuous.bounded_above_of_compact_support hc

private theorem phase_whole_eq : phase .whole = (volume : Measure Phase) :=
  (Measure.volume_eq_prod V V).symm

private theorem norm_mul_bound {a b C : ℝ} (h : ‖b‖ ≤ C) :
    ‖a * b‖ ≤ C * |a| := by
  calc
    ‖a * b‖ = ‖b‖ * |a| := by
      rw [norm_mul, Real.norm_eq_abs a, mul_comm |a| ‖b‖]
    _ ≤ C * |a| := mul_le_mul_of_nonneg_right h (abs_nonneg a)

theorem weighted_continuity {B : Kernel} {T : ℝ} {F : Trajectory}
    (sol : Solution .whole B (Icc 0 T) F) {W : Gas}
    (hd : ContDiff ℝ smoothOrder W) (hc : HasCompactSupport W) :
    ContinuousOn (weightedMoment F W) (Icc 0 T) ∧
    (∀ u ∈ Icc 0 T, Integrable (fun p : Phase => F u p * W p.1)) := by
  obtain ⟨C, hC⟩ := weight_bounded hd hc
  have hi : ∀ u ∈ Icc 0 T, Integrable (F u) (volume : Measure Phase) := by
    intro u hu
    have h := sol.integrable u hu
    rwa [phase_whole_eq] at h
  have hWm : AEStronglyMeasurable (fun p : Phase => W p.1) (volume : Measure Phase) :=
    (hd.continuous.comp continuous_fst).aestronglyMeasurable
  have hint : ∀ u ∈ Icc 0 T, Integrable (fun p : Phase => F u p * W p.1) := by
    intro u hu
    have hg : Integrable (fun p : Phase => C * |F u p|) := (hi u hu).abs.const_mul C
    exact hg.mono' ((hi u hu).aestronglyMeasurable.mul hWm)
      (Eventually.of_forall fun p => norm_mul_bound (hC p.1))
  refine ⟨?_, hint⟩
  intro t ht
  have hz : Tendsto (fun s => C * ∫ p : Phase, |F s p - F t p|)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    have h := sol.continuous t ht
    rw [phase_whole_eq] at h
    simpa only [mul_zero] using h.const_mul C
  change Tendsto (weightedMoment F W) (𝓝[Icc 0 T] t) (𝓝 (weightedMoment F W t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with s hs
  change ‖weightedMoment F W s - weightedMoment F W t‖ ≤
    C * ∫ p : Phase, |F s p - F t p|
  have hdiff : weightedMoment F W s - weightedMoment F W t =
      ∫ p : Phase, (F s p - F t p) * W p.1 := by
    change (∫ p : Phase, F s p * W p.1) - (∫ p : Phase, F t p * W p.1) =
      ∫ p : Phase, (F s p - F t p) * W p.1
    refine (integral_sub (hint s hs) (hint t ht)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change F s p * W p.1 - F t p * W p.1 = (F s p - F t p) * W p.1
    ring
  have hg : Integrable (fun p : Phase => C * |F s p - F t p|) :=
    ((hi s hs).sub (hi t ht)).abs.const_mul C
  rw [hdiff]
  calc
    ‖∫ p : Phase, (F s p - F t p) * W p.1‖
        ≤ ∫ p : Phase, C * |F s p - F t p| :=
      norm_integral_le_of_norm_le hg
        (Eventually.of_forall fun p => norm_mul_bound (hC p.1))
    _ = C * ∫ p : Phase, |F s p - F t p| := integral_const_mul C _
end Matter
end

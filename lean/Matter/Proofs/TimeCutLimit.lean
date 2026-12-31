-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.TimeCutTest

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem time_cut_limit (R : ℝ → ℝ) {s t T : ℝ} (hs : 0 ≤ s) (h : s ≤ t)
    (ht : t ≤ T) (hr : IntegrableOn R (Icc 0 T)) :
    Tendsto (fun δ => ∫ u in Icc 0 T, R u * timeCut s t δ u) (𝓝[>] 0)
      (𝓝 (∫ u in Icc s t, R u)) := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have heq : (∫ u in Icc s t, R u) = ∫ u in Icc 0 T, (Ioo s t).indicator R u := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans hsub),
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |R u|) ?_ ?_ hr.abs ?_
  · refine Eventually.of_forall fun δ => ?_
    have hc : Continuous (timeCut s t δ) :=
      (ramp_smooth (s+δ) δ).continuous.sub (ramp_smooth (t-2*δ) δ).continuous
    exact hr.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · refine Eventually.of_forall fun δ => ae_of_all _ fun u => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    have hcut (a : ℝ) : ramp a δ u ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [timeCut,abs_le]
    constructor <;> linarith [(hcut (s+δ)).1, (hcut (s+δ)).2,
      (hcut (t-2*δ)).1, (hcut (t-2*δ)).2]
  · have hne : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) T), u ≠ s ∧ u ≠ t := by
      apply ae_restrict_of_ae
      exact (show ∀ᵐ u : ℝ, u ≠ s by simp [ae_iff]).and (by simp [ae_iff])
    filter_upwards [hne] with u hu
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hu.1 with h₁|h₁
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (t-u)/2 by linarith)] with δ hδ
      rw [indicator_of_notMem (show u ∉ Ioo s t from fun h => h.1.not_ge h₁.le),
        timeCut, ramp_eq_zero hδ.1 (by linarith [hδ.1]),
        ramp_eq_zero hδ.1 (by linarith [hδ.2]), sub_zero, mul_zero]
    rcases lt_or_gt_of_ne hu.2 with h₂|h₂
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (u-s)/2 by linarith),
        Ioo_mem_nhdsGT (show 0 < (t-u)/2 by linarith)] with δ hδ hδ'
      rw [indicator_of_mem (show u ∈ Ioo s t from ⟨h₁,h₂⟩),
        timeCut, ramp_eq_one hδ.1 (by linarith [hδ.2]),
        ramp_eq_zero hδ.1 (by linarith [hδ'.2]), sub_zero, mul_one]
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (u-s)/2 by linarith)] with δ hδ
      rw [indicator_of_notMem (show u ∉ Ioo s t from fun h => h.2.not_ge h₂.le),
        timeCut, ramp_eq_one hδ.1 (by linarith [hδ.2]),
        ramp_eq_one hδ.1 (by linarith [hδ.1]), sub_self, mul_zero]
end Matter
end

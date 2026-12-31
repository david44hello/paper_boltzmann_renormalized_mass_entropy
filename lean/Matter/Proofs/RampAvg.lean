-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem ramp_average (q : ℝ → ℝ) {a T : ℝ} (ha : a ∈ Icc 0 T)
    (hq : ContinuousOn q (Icc 0 T)) (f : ℝ → ℝ → ℝ)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), Continuous (f δ) ∧ (∀ u, 0 ≤ f δ u) ∧
      (∀ u, 2*δ < |u-a| → f δ u = 0) ∧ (∫ u in Icc 0 T, f δ u) = 1) :
    Tendsto (fun δ => ∫ u in Icc 0 T, q u * f δ u) (𝓝[>] 0) (𝓝 (q a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hc⟩ := Metric.continuousWithinAt_iff.mp (hq a ha) (ε/2) (half_pos hε)
  filter_upwards [h, Ioo_mem_nhdsGT (half_pos hd)] with δ hf hδ
  obtain ⟨hcont,hp,hz,hi⟩ := hf
  have ha' : IntegrableOn (fun u => q u * f δ u) (Icc 0 T) :=
    (hq.mul hcont.continuousOn).integrableOn_Icc
  have hi' : IntegrableOn (f δ) (Icc 0 T) := hcont.continuousOn.integrableOn_Icc
  have he : q a = ∫ u in Icc 0 T, q a * f δ u := by
    rw [integral_const_mul, hi, mul_one]
  rw [Real.dist_eq, he, ← integral_sub ha' (hi'.const_mul _), ← Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _) _
  calc
    _ ≤ ∫ u in Icc 0 T, ε/2 * f δ u := by
      refine integral_mono_ae (ha'.sub (hi'.const_mul _)).norm (hi'.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      change ‖q u * f δ u - q a * f δ u‖ ≤ ε/2 * f δ u
      by_cases hnear : 2*δ < |u-a|
      · simp [hz u hnear]
      have hdist : dist u a < d := by rw [Real.dist_eq]; linarith [hδ.2]
      have hq' := hc hu hdist
      rw [Real.dist_eq] at hq'
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _)]
      exact mul_le_mul_of_nonneg_right hq'.le (hp _)
    _ < ε := by rw [integral_const_mul, hi, mul_one]; linarith
end Matter
end

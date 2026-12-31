-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem blur_tendsto {g : Gas} (hm : Measurable g) (hi : Integrable g)
    (hw : Integrable (weight 1))
    (ht : Tendsto (fun a : V => ∫ x, |g (x-a) - g x|) (𝓝 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ∫ x, |(∫ y, weight 1 y * g (x-r • y)) -
      (∫ y, weight 1 y) * g x|) (𝓝[>] 0) (𝓝 0) := by
  let D (r : ℝ) (x y : V) := weight 1 y * (g (x-r • y) - g x)
  let B (y : V) := |weight 1 y| * ((∫ x, |g x|) + (∫ x, |g x|))
  have hB : Integrable B := hw.abs.mul_const _
  have hM (r : ℝ) : Measurable (Function.uncurry (D r)) := by
    exact (show Continuous (fun p : Phase => weight 1 p.2) by unfold weight; fun_prop).measurable.mul
      ((hm.comp (show Measurable (fun p : Phase => p.1-r • p.2) by fun_prop)).sub
        (hm.comp measurable_fst))
  have hshift (a : V) : Integrable (fun x => g (x-a)) := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable hi
  let H (r : ℝ) (y : V) := ∫ x, ‖D r x y‖
  have hformula (r : ℝ) (y : V) :
      H r y = |weight 1 y| * ∫ x, |g (x-r • y) - g x| := by
    simp only [H,D,Real.norm_eq_abs,abs_mul,integral_const_mul]
  have hle (r : ℝ) (y : V) : ‖H r y‖ ≤ B y := by
    rw [Real.norm_of_nonneg (show 0 ≤ H r y from integral_nonneg fun _ => norm_nonneg _),
      hformula]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := (hshift (r • y)).abs
    have he : (∫ x, |g (x-r • y)|) = ∫ x, |g x| :=
      integral_sub_right_eq_self (fun x => |g x|) (r • y)
    calc
      _ ≤ ∫ x, |g (x-r • y)| + |g x| := by
        apply integral_mono ((hshift _).sub hi).abs (h.add hi.abs)
        intro x
        exact abs_sub _ _
      _ = _ := by rw [integral_add h hi.abs,he]
  have hH (r : ℝ) : Integrable (H r) :=
    hB.mono' (hM r).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ (hle r))
  have hD (r : ℝ) : Integrable (Function.uncurry (D r)) (volume.prod volume) := by
    apply (integrable_prod_iff' (hM r).aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ fun y => ((hshift (r • y)).sub hi).const_mul (weight 1 y),hH r⟩
  have ht' : Tendsto (fun r => ∫ y, H r y) (𝓝[>] 0) (𝓝 (∫ _ : V, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun r => (hH r).1) (Eventually.of_forall fun r => ae_of_all _ (hle r))
      hB (ae_of_all _ fun y => ?_)
    have hy : Tendsto (fun r : ℝ => r • y) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ht0.smul_const y
    simpa only [hformula,Function.comp_apply,mul_zero] using
      (ht.comp hy).const_mul |weight 1 y|
  rw [integral_zero] at ht'
  apply squeeze_zero (fun r => integral_nonneg fun _ => abs_nonneg _) _ ht'
  intro r
  unfold H
  rw [← integral_integral_swap (f := fun x y => ‖D r x y‖) (hD r).norm]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hD r).norm.integral_prod_left ?_
  filter_upwards [(hD r).prod_right_ae] with x hx
  have h₂ := hw.mul_const (g x)
  have h₁ : Integrable (fun y => weight 1 y * g (x-r • y)) := by
    apply (hx.add h₂).congr
    filter_upwards with y
    simp [Function.uncurry,D,mul_sub]
  have hh := norm_integral_le_integral_norm (μ := volume) (D r x)
  rw [Real.norm_eq_abs,show (D r x) = fun y => weight 1 y * g (x-r • y) -
    weight 1 y * g x by ext y; simp [D,mul_sub],integral_sub h₁ h₂,integral_mul_const] at hh
  simpa only [D,mul_sub] using hh
end Matter
end

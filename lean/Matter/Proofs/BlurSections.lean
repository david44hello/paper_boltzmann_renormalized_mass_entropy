-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem blur_section {g : Gas} (hm : Measurable g) (hi : Integrable g)
    (hw : Integrable (weight 1)) (r : ℝ) :
    Integrable (fun x => ∫ y, weight 1 y * g (x-r • y)) := by
  have hwc : Continuous (weight 1) := by
    change Continuous fun x : V => Real.exp (- ‖(1 : ℝ)⁻¹ • x‖ ^ 2)
    exact Real.continuous_exp.comp
      (((continuous_const_smul ((1 : ℝ)⁻¹)).norm.pow 2).neg)
  have hFm : Measurable (fun p : V × V => weight 1 p.2 * g (p.1 - r • p.2)) :=
    (hwc.measurable.comp measurable_snd).mul
      (hm.comp (continuous_fst.sub ((continuous_const_smul r).comp continuous_snd)).measurable)
  have hF : Integrable (fun p : V × V => weight 1 p.2 * g (p.1 - r • p.2))
      ((volume : Measure V).prod (volume : Measure V)) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have htrans : Integrable (fun x => g (x - r • y)) := by
        simpa only [sub_eq_add_neg] using hi.comp_add_right (-(r • y))
      exact htrans.const_mul (weight 1 y)
    · have hnorm : ∀ y : V, (∫ x, ‖weight 1 y * g (x - r • y)‖) = ‖weight 1 y‖ * ∫ x, ‖g x‖ := by
        intro y
        simp_rw [norm_mul, integral_const_mul, sub_eq_add_neg]
        rw [integral_add_right_eq_self (fun x => ‖g x‖) (-(r • y))]
      simp_rw [hnorm]
      exact hw.norm.mul_const (∫ x, ‖g x‖)
  exact hF.integral_prod_left

theorem extract_section {f : ℝ → Gas} {g : Gas} (hi : ∀ r, Integrable (f r))
    (hg : Integrable g)
    (ht : Tendsto (fun r => ∫ x, |f r x - g x|) (𝓝[>] 0) (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ ∀ᵐ x, Tendsto (fun n => f (r n) x) atTop (𝓝 (g x)) := by
  have hLp : Tendsto (fun r => eLpNorm (f r - g) 1 volume) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun r => ?_)
    have hi' := (hi r).sub hg
    dsimp only [Function.comp_apply]
    rw [eLpNorm_one_eq_lintegral_eNorm hi'.1]
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using ofReal_integral_norm_eq_lintegral_eNorm hi'
  obtain ⟨r,hr,he⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hLp).exists_seq_tendsto_ae'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually self_mem_nhdsWithin)
  refine ⟨fun n => r (n+N),fun n => hN _ (by omega),?_⟩
  filter_upwards [he] with x hx
  exact hx.comp (tendsto_add_atTop_nat N)

end Matter
end

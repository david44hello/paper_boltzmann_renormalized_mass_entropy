-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.OscCap

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem tail_integral (P : ℝ → ℝ≥0∞) (ha : ∀ t, P t ≤ 1)
    (hb : ∀ t > 4, P t ≤ ENNReal.ofReal (4*t ^ (-(4/3:ℝ)))) :
    (∫⁻ t in Ioi 0, P t) ≤ ENNReal.ofReal 16 := by
  have h1 : (∫⁻ t in Ioc 0 4, P t) ≤ ENNReal.ofReal 4 := by
    apply le_trans (lintegral_mono ha)
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hl : -(4/3:ℝ) < -1 := by norm_num
  have h2 : (∫⁻ t in Ioi 4, P t) ≤ ENNReal.ofReal 12 := by
    let f := fun t : ℝ => 4*t ^ (-(4/3:ℝ))
    have hi : IntegrableOn f (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hl zero_lt_one).const_mul 4
    have hn : 0 ≤ᵐ[volume.restrict (Ioi 1)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := zero_lt_one.trans ht
      unfold f
      positivity
    have hv : (∫ t in Ioi 1, f t) = 12 := by
      unfold f
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hl zero_lt_one, Real.one_rpow]
      norm_num
    rw [← hv, ofReal_integral_eq_lintegral_ofReal hi hn]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi (show (1:ℝ) ≤ 4 by norm_num)))
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t ht)
  have hs : Ioi (0 : ℝ) = Ioc 0 4 ∪ Ioi 4 := by
    ext t
    simp only [mem_union, mem_Ioi, mem_Ioc]
    grind
  rw [hs]
  apply (lintegral_union_le ..).trans
  apply (add_le_add h1 h2).trans
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Lemma 2.1 for the explicit oscillating kernel. Both orders of the
two speeds are allowed, with the larger speed determining the bound. -/
theorem osc_mean (v : V) {r : ℝ} (hr : 0 < r) :
    (∫⁻ σ : Direction, ENNReal.ofReal (freq (v - r • σ.val)) ∂angular) ≤
      ENNReal.ofReal (16 * osc (max ‖v‖ r)) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let b := osc (max ‖v‖ r)
  have hp : 0 < b := oscillating_hyp.positive _ (hr.trans_le (le_max_right ..))
  let f := fun σ : Direction => freq (v - r • σ.val) / b
  have hm : Measurable f := by
    apply Measurable.div_const
    exact freq_meas.comp (by fun_prop : Measurable (fun σ : Direction => v - r • σ.val))
  have hn : 0 ≤ᵐ[angular] f :=
    ae_of_all _ fun σ => div_nonneg (freq_nn _) hp.le
  have hi : (∫⁻ σ, ENNReal.ofReal (f σ) ∂angular) ≤ ENNReal.ofReal 16 := by
    rw [lintegral_eq_lintegral_meas_lt angular hn hm.aemeasurable]
    exact tail_integral _ (fun _ => prob_le_one) (fun _ ht => osc_cap _ hr ht)
  have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ ENNReal.ofReal b by positivity)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hp.le,
    mul_comm b] at h
  simpa only [f, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne'] using h

end Matter
end

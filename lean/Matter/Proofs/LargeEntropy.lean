-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Rates

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem point_from_large (large : LargeDensityEstimate) : PointEntropy := by
  intro g hg hi hd
  have hm : 0 ≤ mass g := integral_nonneg_of_ae hg
  rcases hm.eq_or_lt with hz | hp
  · have hzero : g =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hg hi).mp hz.symm
    refine hi.congr ?_
    filter_upwards [hzero] with v hv
    change g v = (0 : ℝ) at hv
    simp [logDensity, hv]
  obtain ⟨R, c, hR, hc, hbound⟩ := large g hg hi hp
  let s := {v | R ≤ g v}
  have hs : NullMeasurableSet s volume :=
    hi.aemeasurable.nullMeasurable
      (show MeasurableSet (Ici R) from measurableSet_Ici)
  have hfin : (∫⁻ v in s, ENNReal.ofReal (logDensity g v)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro heq
    change ENNReal.ofReal c * (∫⁻ v in s, ENNReal.ofReal (logDensity g v))
      ≤ dissipation hard g at hbound
    rw [heq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hbound
    exact hd (top_unique hbound)
  have hmeas :
      AEStronglyMeasurable (fun v => max 0 (logDensity g v)) volume := by
    have hf : Measurable (fun x : ℝ => max 0 (x * Real.log x)) :=
      measurable_const.max (measurable_id.mul Real.measurable_log)
    exact (hf.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable
  have hlarge : IntegrableOn (fun v => max 0 (logDensity g v)) s := by
    have hnn : ∀ᵐ v ∂volume.restrict s, 0 ≤ max 0 (logDensity g v) :=
      Eventually.of_forall fun _ => le_max_left _ _
    refine ⟨hmeas.restrict, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    refine lt_of_le_of_lt (lintegral_mono ?_) hfin
    intro v
    change ENNReal.ofReal (max 0 (logDensity g v)) ≤
      ENNReal.ofReal (logDensity g v)
    rcases le_total 0 (logDensity g v) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_zero]
      exact bot_le
  have hsmall : IntegrableOn (fun v => max 0 (logDensity g v)) sᶜ := by
    have hb : Integrable (fun v => g v * Real.log R) (volume.restrict sᶜ) :=
      (hi.mul_const (Real.log R)).restrict
    refine hb.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem₀ hs.compl, ae_restrict_of_ae hg] with v hv hv0
    change ¬ R ≤ g v at hv
    change ‖max 0 (logDensity g v)‖ ≤ g v * Real.log R
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le (mul_nonneg hv0 (Real.log_nonneg hR)) ?_
    rcases hv0.eq_or_lt with hz | hpos
    · simp [logDensity, ← hz]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos (lt_of_not_ge hv).le) hv0
  simpa [integrableOn_univ] using hlarge.union hsmall

end Matter
end

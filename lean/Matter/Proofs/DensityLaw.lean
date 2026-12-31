-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem law_mass (g : Gas) (hi : Integrable g) (hg : ∀ᵐ v, 0 ≤ g v) :
    (law g).real univ = mass g := by
  change ((volume.withDensity (fun v => ENNReal.ofReal (g v))) univ).toReal =
    ∫ v, g v
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hg]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hg)

theorem law_energy (g : Gas) (hi : Integrable g) (hg : ∀ᵐ v, 0 ≤ g v)
    {E : ℝ} (hE : 0 ≤ E)
    (he : (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂law g) = ENNReal.ofReal E) :
    kinetic g ∧ energy g = E := by
  have hn : 0 ≤ᵐ[volume] (fun v : V => ‖v‖ ^ 2 * g v) := by
    filter_upwards [hg] with v hv
    exact mul_nonneg (sq_nonneg ‖v‖) hv
  have hc : Continuous (fun v : V => ‖v‖ ^ 2) := by fun_prop
  let g' := hi.aemeasurable.mk g
  have hgm : Measurable g' := hi.aemeasurable.measurable_mk
  have hge : g =ᵐ[volume] g' := hi.aemeasurable.ae_eq_mk
  have hlaw : law g = volume.withDensity (fun v => ENNReal.ofReal (g' v)) := by
    unfold law
    refine Measure.ext fun s hs => ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hge] with v hv
    exact congrArg ENNReal.ofReal hv
  have hlin : (∫⁻ v : V, ENNReal.ofReal (‖v‖ ^ 2 * g v)) =
      ENNReal.ofReal E := by
    rw [← he, hlaw, lintegral_withDensity_eq_lintegral_mul_non_measurable]
    · apply lintegral_congr_ae
      filter_upwards [hge] with v hv
      change ENNReal.ofReal (‖v‖ ^ 2 * g v) =
        ENNReal.ofReal (g' v) * ENNReal.ofReal (‖v‖ ^ 2)
      rw [hv, ENNReal.ofReal_mul (sq_nonneg ‖v‖), mul_comm]
    all_goals
      first
      | exact hgm.ennreal_ofReal
      | exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      | exact hc.measurable.ennreal_ofReal
      | exact hc.measurable.ennreal_ofReal.aemeasurable
  have hk : Integrable (fun v : V => ‖v‖ ^ 2 * g v) := by
    refine ⟨?_, ?_⟩
    · exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal hn, hlin]
      exact ENNReal.ofReal_lt_top
  refine ⟨hk, ?_⟩
  unfold energy
  have heq := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hk hn).trans hlin)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    ENNReal.toReal_ofReal hE] at heq
  exact heq

theorem source_of_law {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) {f : Flow} (hf : ∀ t ≥ 0, μ t = law (f t)) :
    AtRest A g J f := by
  intro φ hφ t ht
  obtain ⟨hint, heq⟩ := h.balance φ hφ t ht
  have hr : EqOn (fun s => weakRate A φ (μ s))
      (fun s => weakRate A φ (law (f s))) (Icc 0 t) := by
    intro s hs
    exact congrArg (weakRate A φ) (hf s hs.1)
  refine ⟨hint.congr_fun hr measurableSet_Icc, ?_⟩
  rw [hf t ht, setIntegral_congr_fun measurableSet_Icc hr] at heq
  exact heq

end Matter
end

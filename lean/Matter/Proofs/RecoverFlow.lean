-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverLift

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

structure Solution (κ : Model) (g : Gas) (J : ℝ → ℝ) (μ : ℝ → Measure V) (f : Flow)
    : Prop extends Family κ g J μ where
  joint : Measurable (Function.uncurry f)
  nn : ∀ t v, 0 ≤ f t v
  same : ∀ t v w, ‖v‖ = ‖w‖ → f t v = f t w
  eq : ∀ t ≥ 0, law (f t) = μ t

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem exists_solution (h : Family κ g J μ) : ∃ f, Solution κ g J μ f := by
  obtain ⟨D,hm,hr,he⟩ := radial_lift h
  refine ⟨fun t v => (D t v).toReal,h,hm.ennreal_toReal,
    fun _ _ => ENNReal.toReal_nonneg,fun t v w hv => congrArg _ (hr t v w hv),fun t ht => ?_⟩
  have hd : Measurable (D t) := hm.of_uncurry_left
  have hfin : (∫⁻ v, D t v) ≠ ⊤ := by
    have he' := h.weak.finite t ht
    rwa [← he _ ht,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he'
  refine Eq.trans (withDensity_congr_ae ?_) (he _ ht)
  filter_upwards [ae_lt_top hd hfin] with v hv
  exact ENNReal.ofReal_toReal hv.ne

theorem Solution.slice (h : Solution κ g J μ f) (t) : Measurable (f t) := h.joint.of_uncurry_left

theorem Solution.rad (h : Solution κ g J μ f) (t) : radial (f t) := by
  refine ⟨fun r => f t (r • Exchange.stdBasis 0),ae_of_all _ fun v => h.same _ _ _ ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_norm,Exchange.stdBasis_norm,mul_one]

theorem Solution.integrable (h : Solution κ g J μ f) (ht : 0 ≤ t) : Integrable (f t) := by
  refine ⟨(h.slice _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (h.nn t))).mpr ?_⟩
  have he := h.weak.finite t ht
  rw [← h.eq _ ht,law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  exact lt_top_iff_ne_top.mpr he

theorem Solution.mass_eq (h : Solution κ g J μ f) (ht : 0 ≤ t) : mass (f t) = mass g + J t := by
  rw [← law_mass _ (h.integrable ht) (ae_of_all _ (h.nn t)), h.eq _ ht, h.weak.mass_eq t ht]

theorem Solution.start (h : Solution κ g J μ f) : f 0 =ᵐ[volume] g := by
  have he : law (f 0) = law g := (h.eq _ le_rfl).trans h.weak.initial
  unfold law at he
  rw [withDensity_eq_iff_of_sigmaFinite (h.slice _).ennreal_ofReal.aemeasurable
    h.init.2.2.1.aemeasurable.ennreal_ofReal] at he
  filter_upwards [he,h.init.1] with v hv hg
  exact (ENNReal.ofReal_eq_ofReal_iff (h.nn _ _) hg).mp hv

end Recover

end Matter
end

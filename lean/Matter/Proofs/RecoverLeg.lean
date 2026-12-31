-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverRoles

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

def weigh (f : ℝ → ℝ) (v : V) := e v * f (e v)
def pay (κ : Model) (q : Triple → V) (f : ℝ → ℝ) (x : Triple) := weigh f (q x) * factor κ x

structure ScaleTest (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ z, 0 ≤ f z
  upper : ∀ z, f z ≤ 1

variable {q : Triple → V} {f : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}

theorem pay_meas (κ : Model) (hq : Role q) (hf : ScaleTest f) : Measurable (pay κ q f) := by
  have he := e_cont.measurable.comp hq.meas
  exact (he.mul (hf.meas.comp he)).mul (factor_meas κ)

theorem pay_range (κ : Model) (hf : ScaleTest f) (q : Triple → V) (x : Triple) :
    pay κ q f x ∈ Icc 0 (e (q x)*factor κ x) :=
  ⟨mul_nonneg (mul_nonneg (e_nn _) (hf.nn _)) (factor_nn κ _),
   mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (e_nn _) (hf.upper _)) (factor_nn κ _)⟩

theorem pay_int (h : Family κ g J μ) {t : ℝ} (ht : 0 ≤ t) (hq : Role q) (hf : ScaleTest f) :
    Integrable (pay κ q f) (trials (μ t)) := by
  refine ⟨(pay_meas κ hq hf).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => (pay_range κ hf q x).1)).mpr ?_⟩
  refine lt_of_le_of_lt ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (pay_range κ hf q x).2).trans (uniform_cost h hq (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))) ?_
  finiteness

theorem leg_L (κ : Model) (ν : Measure Triple) (hq : Role q) (hf : ScaleTest f) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂leg κ ν q) = ∫⁻ x, ENNReal.ofReal (pay κ q f x) ∂ν := by
  rw [leg,lintegral_map hf.meas.ennreal_ofReal (e_cont.measurable.comp hq.meas),
    lintegral_withDensity_eq_lintegral_mul _ (g := fun a => ENNReal.ofReal (f ((e ∘ q) a))) (hq.density_meas κ)
      (hf.meas.ennreal_ofReal.comp (e_cont.measurable.comp hq.meas))]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,Function.comp_apply,density,pay,weigh]
  rw [← ENNReal.ofReal_mul (mul_nonneg (e_nn _) (factor_nn κ _))]
  congr 1
  ring

theorem leg_eval (h : Family κ g J μ) (T : ℝ) (hq : Role q) (hf : ScaleTest f) :
    IntegrableOn (fun t => ∫ x, pay κ q f x ∂trials (μ t)) (Icc 0 T) ∧
    (∫ z, f z ∂leg κ (history μ T) q) =
      ∫ t in Icc 0 T, ∫ x, pay κ q f x ∂trials (μ t) := by
  let F := fun t => ∫⁻ x, ENNReal.ofReal (pay κ q f x) ∂batches μ t
  have hm : Measurable F :=
    (Measure.measurable_lintegral (pay_meas κ hq hf).ennreal_ofReal).comp h.meas_trials
  have he : (∫⁻ t in Icc 0 T, F t) = ∫⁻ z, ENNReal.ofReal (f z) ∂leg κ (history μ T) q := by
    rw [leg_L κ _ hq hf,history,Measure.lintegral_bind h.meas_trials.aemeasurable
      (pay_meas κ hq hf).ennreal_ofReal.aemeasurable]
  let : IsFiniteMeasure (leg κ (history μ T) q) := leg_finite h hq T
  have hi : Integrable f (leg κ (history μ T) q) := int_bdd hf.meas fun z =>
    (abs_of_nonneg (hf.nn z)).trans_le (hf.upper z)
  have hn : (∫⁻ t in Icc 0 T, F t) ≠ ⊤ := by
    rw [he,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf.nn)]
    exact ENNReal.ofReal_ne_top
  have ha : (fun t => (F t).toReal) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => ∫ x, pay κ q f x ∂trials (μ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (pay_range κ hf q x).1)
      (pay_meas κ hq hf).aestronglyMeasurable]
    simp only [F,batches,frozen_eq ht.1]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn).congr ha,?_⟩
  rw [← integral_congr_ae ha,integral_toReal hm.aemeasurable (ae_lt_top hm hn),
    he, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf.nn) hf.meas.aestronglyMeasurable]

end Recover

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem Solution.trials_eq (h : Solution κ g J μ f) (ht : 0 ≤ t)
    {A : Triple → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ p, A p ∂trials (μ t)) =
      ∫⁻ v, ∫⁻ w, ∫⁻ σ, F f t v * (F f t w * A ((v,w),σ)) ∂angular := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have := h.fin ht
  have hp : Measurable (fun p : Phase => ∫⁻ σ, A (p,σ) ∂angular) :=
    hA.lintegral_prod_right'
  have hf : Measurable (F f t) := h.fm.of_uncurry_left
  let G := fun v w => ∫⁻ σ, A ((v,w),σ) ∂angular
  have hg : Measurable (fun v => ∫⁻ w, G v w ∂μ t) := hp.lintegral_prod_right'
  rw [trials,lintegral_prod _ hA.aemeasurable,lintegral_prod _ hp.aemeasurable]
  change (∫⁻ v, ∫⁻ w, G v w ∂μ t ∂μ t) = _
  have hμ : μ t = volume.withDensity (F f t) := (h.eq _ ht).symm
  conv_lhs =>
    arg 1
    rw [hμ]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
  apply lintegral_congr
  intro v
  have hm : Measurable (G v) := hp.comp ((measurable_const (a := v)).prodMk measurable_id)
  rw [Pi.mul_apply,hμ,lintegral_withDensity_eq_lintegral_mul _ hf hm,
    ← lintegral_const_mul' (F f t v) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  simp only [Pi.mul_apply,G]
  rw [← lintegral_const_mul' (F f t w) _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (F f t v) _ ENNReal.ofReal_ne_top]

def total (κ : Model) (f : Flow) (t : ℝ) (a : V → ℝ≥0∞) (q : Triple → V) :=
  ∫⁻ v, ∫⁻ w, ∫⁻ σ, a (q ((v,w),σ)) * (W κ v w * (F f t v * F f t w)) ∂angular

theorem Solution.total_eq (h : Solution κ g J μ f) (ht : 0 ≤ t)
    {a : V → ℝ≥0∞} (ha : Measurable a) {q : Triple → V} (hq : Role q) :
    (∫⁻ p, a (q p) * ENNReal.ofReal (factor κ p) ∂trials (μ t)) = total κ f t a q := by
  rw [h.trials_eq ht (A := fun p => a (q p) * ENNReal.ofReal (factor κ p)) ((ha.comp hq.meas).fun_mul (factor_meas κ).ennreal_ofReal)]
  exact lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => by
    simp only [factor,v₁,v₂,W]
    ac_rfl

end Recover

end Matter
end

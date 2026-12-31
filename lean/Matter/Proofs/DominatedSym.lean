-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma ereal_of_finite_ennreal (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    (x : EReal) = (x.toReal : EReal) := by
  lift x to NNReal using hx
  rfl

theorem converge_sym {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (D : X → ℝ≥0∞) (H : X → ℝ)
    (hi : ∀ n, Integrable (f n) μ) (hH : Integrable H μ)
    (hD : AEMeasurable D μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, D x ≠ ⊤ → |f n x| ≤ (D x).toReal + H x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (f n x : EReal)) atTop (𝓝 (D x : EReal)))
    (hfin : (∫⁻ x, D x ∂μ) ≠ ⊤) :
    Tendsto (fun n => (↑(∫ x, f n x ∂μ) : EReal)) atTop (𝓝 (↑(∫⁻ x, D x ∂μ) : EReal)) := by
  have hne : ∀ᵐ x ∂μ, D x ≠ ⊤ := by
    have hmk : (∫⁻ x, hD.mk D x ∂μ) ≠ ⊤ := by
      rw [← lintegral_congr_ae hD.ae_eq_mk]
      exact hfin
    filter_upwards [hD.ae_eq_mk, ae_lt_top hD.measurable_mk hmk] with x hx hlt
    rw [hx]
    exact hlt.ne
  have hDi : Integrable (fun x => (D x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hD hfin
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ (D x).toReal + H x := by
    intro n
    filter_upwards [hne, hb n] with x hx h
    rw [Real.norm_eq_abs]
    exact h hx
  have hreal : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (D x).toReal) := by
    filter_upwards [hne, hlim] with x hx hl
    rw [ereal_of_finite_ennreal _ hx] at hl
    exact EReal.tendsto_coe.mp hl
  have hnn : ∀ᵐ x ∂μ, 0 ≤ (D x).toReal :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hInt : (∫ x, (D x).toReal ∂μ) = (∫⁻ x, D x ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hDi.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    apply lintegral_congr_ae
    filter_upwards [hne] with x hx
    exact ENNReal.ofReal_toReal hx
  rw [ereal_of_finite_ennreal _ hfin, ← hInt]
  apply EReal.tendsto_coe.mpr
  exact tendsto_integral_of_dominated_convergence (fun x => (D x).toReal + H x)
    (fun n => (hi n).aestronglyMeasurable) (hDi.add hH) hbound hreal

end Matter
end

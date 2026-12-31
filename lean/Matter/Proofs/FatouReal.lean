-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem fatou_to_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : ℕ → X → ℝ) (g b : X → ℝ) (hi : ∀ n, Integrable (G n) μ)
    (hb : Integrable b μ)
    (hl : ∀ n, ∀ᵐ x ∂μ, 0 ≤ G n x + b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hno : ¬ Integrable g μ) :
    Tendsto (fun n => ∫ x, G n x ∂μ) atTop atTop := by
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hi n).aestronglyMeasurable) hlim
  have hinf : (∫⁻ x, ‖g x + b x‖ₑ ∂μ) = ∞ := by
    by_contra h
    have hgb : Integrable (fun x => g x + b x) μ :=
      ⟨hgm.add hb.aestronglyMeasurable, lt_top_iff_ne_top.mpr h⟩
    have hsub : Integrable (fun x => g x + b x - b x) μ := hgb.sub hb
    apply hno
    simpa using hsub
  let F : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (G n x + b x)
  have hF : ∀ n, AEMeasurable (F n) μ := by
    intro n
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hi n).add hb).aemeasurable
  have hla : ∀ᵐ x ∂μ, ∀ n, 0 ≤ G n x + b x :=
    ae_all_iff.mpr hl
  have heq : (∫⁻ x, ‖g x + b x‖ₑ ∂μ) =
      ∫⁻ x, liminf (fun n => F n x) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hlim, hla] with x hx hx0
    have ht : Tendsto (fun n => G n x + b x) atTop (𝓝 (g x + b x)) :=
      hx.add tendsto_const_nhds
    have hnonneg : 0 ≤ g x + b x :=
      ge_of_tendsto ht (Eventually.of_forall hx0)
    have ht' : Tendsto (fun n => F n x) atTop
        (𝓝 (ENNReal.ofReal (g x + b x))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ht
    rw [ht'.liminf_eq]
    change (↑‖g x + b x‖₊ : ℝ≥0∞) = ENNReal.ofReal (g x + b x)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
  have hfatou : (∫⁻ x, liminf (fun n => F n x) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := by
    apply lintegral_liminf_le'
    exact hF
  rw [← heq, hinf] at hfatou
  refine tendsto_atTop.2 fun c => ?_
  have hc : ENNReal.ofReal (c + ∫ x, b x ∂μ) <
      liminf (fun n => ∫⁻ x, F n x ∂μ) atTop :=
    lt_of_lt_of_le ENNReal.ofReal_lt_top hfatou
  filter_upwards [eventually_lt_of_lt_liminf hc] with n hn
  have hi' : Integrable (fun x => G n x + b x) μ := (hi n).add hb
  have hconv : (∫⁻ x, F n x ∂μ) =
      ENNReal.ofReal ((∫ x, G n x ∂μ) + ∫ x, b x ∂μ) := by
    rw [← integral_add (hi n) hb]
    exact (ofReal_integral_eq_lintegral_ofReal hi' (hl n)).symm
  rw [hconv] at hn
  exact le_of_not_gt fun h =>
    hn.not_ge (ENNReal.ofReal_le_ofReal (add_le_add h.le le_rfl))

end Matter
end

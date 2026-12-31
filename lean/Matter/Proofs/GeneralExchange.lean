-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma exchange_relative_norm (v w : V) (σ : Direction) :
    ‖left v w σ - right v w σ‖ = ‖v - w‖ := by
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hsub : left v w σ - right v w σ = ‖v - w‖ • σ.val := by
    unfold left right
    module
  rw [hsub, norm_smul, hσ, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

private lemma exchange_cancel_weight (H : V → V → Direction → ℝ≥0∞) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
      ENNReal.ofReal ‖v - w‖ * ((ENNReal.ofReal ‖v - w‖)⁻¹ * H v w σ) ∂angular) =
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction, H v w σ ∂angular) := by
  apply lintegral_congr_ae
  filter_upwards with v
  apply lintegral_congr_ae
  have hne : ∀ᵐ w : V, w ≠ v := by
    simp [ae_iff]
  filter_upwards [hne] with w hw
  have h0 : ENNReal.ofReal ‖v - w‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm))).ne'
  apply lintegral_congr_ae
  filter_upwards with σ
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- Exchange for any measurable integrand. -/
theorem unweighted_exchange
    (F : V → V → V → V → ℝ≥0∞)
    (hF : Measurable (fun p : (V × V) × (V × V) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
      F v w (left v w σ) (right v w σ) ∂angular) =
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
      F (left v w σ) (right v w σ) v w ∂angular) := by
  let G : V → V → V → V → ℝ≥0∞ :=
    fun v w x y => (ENNReal.ofReal ‖v - w‖)⁻¹ * F v w x y
  have hG : Measurable (fun p : (V × V) × (V × V) =>
      G p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hw : Measurable (fun p : (V × V) × (V × V) =>
        (ENNReal.ofReal ‖p.1.1 - p.1.2‖)⁻¹) := by
      fun_prop
    exact hw.mul hF
  have h := Exchange.collision_exchange_lintegral G hG
  simp only [G, Exchange.vPost_eq, Exchange.wPost_eq, exchange_relative_norm] at h
  exact (exchange_cancel_weight
    (fun v w σ => F v w (left v w σ) (right v w σ))).symm.trans
      (h.trans (exchange_cancel_weight
        (fun v w σ => F (left v w σ) (right v w σ) v w)))

end Matter
end

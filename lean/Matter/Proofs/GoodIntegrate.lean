-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem swap_estimate (f g : V → Direction → ℝ≥0∞) {C : ℝ≥0∞} (hc : C ≠ ⊤)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (h : ∀ σ, (∫⁻ w, f w σ) ≤ C * ∫⁻ u, g u σ) :
    (∫⁻ w, ∫⁻ σ, f w σ ∂angular) ≤ C * ∫⁻ u, ∫⁻ σ, g u σ ∂angular := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hswap (k : V → Direction → ℝ≥0∞) (hk : Measurable (Function.uncurry k)) :
      (∫⁻ w, ∫⁻ σ, k w σ ∂angular) = ∫⁻ σ, (∫⁻ w, k w σ) ∂angular := by
    apply lintegral_lintegral_swap
    exact hk.aemeasurable
  rw [hswap f hf, hswap g hg]
  calc
    _ ≤ ∫⁻ σ, C * (∫⁻ u, g u σ) ∂angular := by
      apply lintegral_mono
      exact h
    _ = _ := by
      apply lintegral_const_mul'
      exact hc

theorem density_estimate {S : Set V} {f : V → V} (hf : Measurable f)
    (hS : MeasurableSet S) (H G : V → ℝ≥0∞)
    (hden : (∫⁻ x in S, H (f x)) ≤ (4:ℝ≥0∞)^(Module.finrank ℝ V) * ∫⁻ y, H y)
    (C : ℝ≥0∞) (hc : C ≠ ⊤) (v : V)
    (hz : ∀ x, x ∉ S → G x = 0)
    (h : ∀ x ∈ S, x ≠ v → G x ≤ C * H (f x)) :
    (∫⁻ x, G x) ≤ C * 64 * ∫⁻ y, H y := by
  have hG : S.indicator G = G := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx G
    · simp [hx, hz x hx]
  have hv : ∀ᵐ x : V, x ≠ v := by
    rw [ae_iff]
    simp
  have hd : (4 : ℝ≥0∞) ^ (Module.finrank ℝ V) = 64 := by
    norm_num [V, finrank_euclideanSpace]
  rw [hd] at hden
  calc
    (∫⁻ x, G x) = ∫⁻ x in S, G x := by
      rw [← lintegral_indicator hS, hG]
    _ ≤ ∫⁻ x in S, C * H (f x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hv] with x hx hxv
      exact h x hx hxv
    _ = C * (∫⁻ x in S, H (f x)) := by
      apply lintegral_const_mul'
      exact hc
    _ ≤ C * (64 * ∫⁻ y, H y) := by
      exact mul_le_mul_of_nonneg_left hden bot_le
    _ = C * 64 * ∫⁻ y, H y := (mul_assoc _ _ _).symm

end Matter
end

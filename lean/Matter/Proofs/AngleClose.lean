-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem approx_inner {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ < δ →
    ∀ σ : Direction, |g (inner ℝ u σ.val) - g (inner ℝ v σ.val)| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuousOn : ContinuousOn g (Icc (-1:ℝ) 1))) ε he
  refine ⟨δ,hd,?_⟩
  intro u v hu hv huv σ
  have hs : ‖σ.val‖ = 1 := by simpa using σ.property
  have h (a : V) : |inner ℝ a σ.val| ≤ ‖a‖ := by
    simpa [hs] using abs_real_inner_le_norm a σ.val
  have h' (a : V) (ha : ‖a‖ = 1) : inner ℝ a σ.val ∈ Icc (-1:ℝ) 1 :=
    abs_le.mp ((h a).trans_eq ha)
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hδ _ (h' _ hu) _ (h' _ hv)
  rw [Real.dist_eq,← inner_sub_left]
  exact (h _).trans_lt huv
end Matter
end

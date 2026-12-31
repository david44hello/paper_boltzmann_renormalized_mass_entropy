-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem continuousOn_integral_of_l1 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {I : Set ℝ} {F : ℝ → X → ℝ}
    (hint : ∀ t ∈ I, Integrable (F t) μ)
    (hc : ∀ t ∈ I,
      Tendsto (fun s => ∫ x, |F s x - F t x| ∂μ) (𝓝[I] t) (𝓝 0)) :
    ContinuousOn (fun t => ∫ x, F t x ∂μ) I := by
  intro t ht
  change Tendsto (fun s => ∫ x, F s x ∂μ) (𝓝[I] t) (𝓝 (∫ x, F t x ∂μ))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hI : ∀ᶠ s in 𝓝[I] t, s ∈ I := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s in 𝓝[I] t, (∫ x, |F s x - F t x| ∂μ) < ε :=
    (hc t ht).eventually (show ∀ᶠ y : ℝ in 𝓝 0, y < ε from Iio_mem_nhds hε)
  filter_upwards [hI, hsmall] with s hs hlt
  change dist (∫ x, F s x ∂μ) (∫ x, F t x ∂μ) < ε
  rw [Real.dist_eq, ← integral_sub (hint s hs) (hint t ht)]
  have hbound : |∫ x, F s x - F t x ∂μ| ≤ ∫ x, |F s x - F t x| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun x => F s x - F t x))
  exact lt_of_le_of_lt hbound hlt

private theorem bounded_of_continuousOn_Icc {T : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, g t ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  exact le_trans (hC (mem_image_of_mem g ht)) (le_max_left _ _)

theorem Solution.bounded_mass {Ω : Region} {B : Kernel} {T : ℝ} {F : Trajectory}
    (h : Solution Ω B (Icc 0 T) F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, totalMass Ω (F t) ≤ M := by
  apply bounded_of_continuousOn_Icc (g := fun t => totalMass Ω (F t))
  exact continuousOn_integral_of_l1 (μ := phase Ω) (F := F)
    h.integrable h.continuous

theorem HomSolution.bounded_mass {B : Kernel} {T : ℝ} {f : Flow}
    (h : HomSolution B (Icc 0 T) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, mass (f t) ≤ M := by
  apply bounded_of_continuousOn_Icc (g := fun t => mass (f t))
  exact continuousOn_integral_of_l1 (μ := volume) (F := f)
    h.integrable h.continuous

end Matter
end

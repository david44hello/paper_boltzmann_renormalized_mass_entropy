-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
open scoped NNReal

theorem inverse_density_image_le (K : ℕ) (hK : 0 < K) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {A : Set E} {g : E → E}
    (hg : LipschitzOnWith K g A) :
    μ (g '' A) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * μ A := by
  letI := FiniteDimensional.proper ℝ E
  let ν : Measure E := μH[Module.finrank ℝ E]
  have hν : ν (g '' A) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * ν A := by
    have h : ν (g '' A) ≤
        ((K : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * ν A := by
      apply hg.hausdorffMeasure_image_le <;> positivity
    simpa [ENNReal.rpow_natCast] using h
  rw [Measure.isAddLeftInvariant_eq_smul_of_regular μ ν,
    Measure.smul_apply, Measure.smul_apply]
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm ((K : ℝ≥0∞) ^ Module.finrank ℝ E)]
  exact mul_le_mul_of_nonneg_left hν (by positivity)

theorem inverse_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {S : Set E} {f : E → E}
    (hf : Measurable f) (hS : MeasurableSet S)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 4 * dist (f x) (f y))
    (H : E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ x in S, H (f x) ∂μ) ≤ (4:ℝ≥0∞)^(Module.finrank ℝ E) * ∫⁻ y, H y ∂μ := by
  have hi : Set.InjOn f S := by
    intro x hx y hy hxy
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa [hxy] using hl x hx y hy
  let g : E → E := Function.invFunOn f S
  have hinv : Set.LeftInvOn g f S := hi.leftInvOn_invFunOn
  have hg : LipschitzOnWith 4 g (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinv hx, hinv hy]
    simpa using hl x hx y hy
  have hμ : (μ.restrict S).map f ≤
      ((4 : ℝ≥0∞) ^ Module.finrank ℝ E) • μ := by
    refine Measure.le_iff.mpr ?_
    intro B hB
    rw [Measure.map_apply hf hB, Measure.restrict_apply' hS,
      Measure.smul_apply, smul_eq_mul]
    have hsub : f ⁻¹' B ∩ S ⊆ g '' (B ∩ f '' S) := by
      rintro x ⟨hxb, hxs⟩
      exact ⟨f x, ⟨hxb, ⟨x, hxs, rfl⟩⟩, hinv hxs⟩
    have hgB : LipschitzOnWith 4 g (B ∩ f '' S) :=
      hg.mono inter_subset_right
    calc
      μ (f ⁻¹' B ∩ S) ≤ μ (g '' (B ∩ f '' S)) := measure_mono hsub
      _ ≤ (4 : ℝ≥0∞) ^ Module.finrank ℝ E * μ (B ∩ f '' S) :=
        inverse_density_image_le 4 (by norm_num) μ hgB
      _ ≤ (4 : ℝ≥0∞) ^ Module.finrank ℝ E * μ B :=
        mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)
  rw [← lintegral_map hH hf]
  calc
    _ ≤ ∫⁻ y, H y ∂(((4 : ℝ≥0∞) ^ Module.finrank ℝ E) • μ) :=
      lintegral_mono' hμ le_rfl
    _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul]

end Matter
end

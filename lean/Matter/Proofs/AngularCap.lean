-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere
public import Matter.Proofs.AngularAverage

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem direction_cap (ω : Direction) (d : ℝ) :
    angular {σ : Direction | ‖σ.val - ω.val‖ ≤ d} ≤ ENNReal.ofReal (d^2/4) := by
  have hunit (τ : Direction) : ‖τ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using τ.property
  have hω : ω.val ≠ 0 := by
    intro h
    simpa [h] using hunit ω
  have hm := angular_marginal ω.val hω
  simp only [hunit ω, div_one] at hm
  have hf : Continuous (fun σ : Direction => inner ℝ ω.val σ.val) := by
    fun_prop
  let s : Set ℝ := Icc (1 - d ^ 2 / 2) 1
  have hs : MeasurableSet s := measurableSet_Icc
  calc
    _ ≤ angular ((fun σ : Direction => inner ℝ ω.val σ.val) ⁻¹' s) := by
      apply measure_mono
      intro σ hσ
      change ‖σ.val - ω.val‖ ≤ d at hσ
      change 1 - d ^ 2 / 2 ≤ inner ℝ ω.val σ.val ∧ inner ℝ ω.val σ.val ≤ 1
      rw [norm_sub_rev] at hσ
      have hsq := norm_sub_sq_real ω.val σ.val
      rw [hunit ω, hunit σ] at hsq
      have hle := pow_le_pow_left₀ (norm_nonneg _) hσ 2
      constructor
      · linarith
      · linarith [sq_nonneg ‖ω.val - σ.val‖]
    _ = (Measure.map (fun σ : Direction => inner ℝ ω.val σ.val) angular) s := by
      rw [Measure.map_apply hf.measurable hs]
    _ = ENNReal.ofReal (1 / 2 : ℝ) * (volume.restrict (Ioo (-1 : ℝ) 1)) s := by
      rw [hm, Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume s := by
      rw [Measure.restrict_apply hs]
      exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)
    _ = ENNReal.ofReal (d ^ 2 / 4) := by
      dsimp [s]
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply congrArg ENNReal.ofReal
      ring

theorem image_cap {F : Direction → V} {R a : ℝ} (hr : 0 ≤ R) (ha : 0 < a)
    (hd : ∀ σ τ, ‖F σ - F τ‖ = a * ‖σ.val - τ.val‖) :
    angular {σ : Direction | ‖F σ‖ ≤ R} ≤ ENNReal.ofReal (R^2/a^2) := by
  rcases Set.eq_empty_or_nonempty {σ : Direction | ‖F σ‖ ≤ R} with h | ⟨ω, hω⟩
  · rw [h, measure_empty]
    exact bot_le
  · change ‖F ω‖ ≤ R at hω
    calc
      _ ≤ angular {σ : Direction | ‖σ.val - ω.val‖ ≤ 2 * R / a} := by
        apply measure_mono
        intro σ hσ
        change ‖F σ‖ ≤ R at hσ
        change ‖σ.val - ω.val‖ ≤ 2 * R / a
        rw [le_div_iff₀ ha, mul_comm, ← hd σ ω]
        linarith [norm_sub_le (F σ) (F ω)]
      _ ≤ ENNReal.ofReal ((2 * R / a) ^ 2 / 4) := direction_cap ω _
      _ = ENNReal.ofReal (R ^ 2 / a ^ 2) := by
        apply congrArg ENNReal.ofReal
        rw [div_pow]
        ring

end Matter
end

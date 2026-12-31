-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def firstMoment (g : Gas) : ℝ := ∫ v, ‖v‖ * g v

private lemma loss_power_bound {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (v w : V) : ‖v - w‖ ^ γ ≤ 1 + ‖v‖ + ‖w‖ := by
  rcases le_total ‖v - w‖ 1 with h | h
  · have hp : ‖v - w‖ ^ γ ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) h h0
    linarith [norm_nonneg v, norm_nonneg w]
  · calc
      ‖v - w‖ ^ γ ≤ ‖v - w‖ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h h1
      _ = ‖v - w‖ := Real.rpow_one _
      _ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + ‖v‖ + ‖w‖ := by linarith

private lemma loss_lintegral_const_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (c : ℝ) (k : α → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal c * k x ∂μ) =
      ENNReal.ofReal c * (∫⁻ x, k x ∂μ) := by
  apply lintegral_const_mul'
  exact ENNReal.ofReal_ne_top

theorem loss_scalar {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (b : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ z : V, z ≠ 0 → (∫⁻ σ : Direction,
      ENNReal.ofReal (b (inner ℝ z σ.val / ‖z‖)) ∂angular) ≤ ENNReal.ofReal A)
    {g : Gas} (hi : Integrable g) (hj : Integrable (fun v => ‖v‖ * g v))
    (hn : ∀ᵐ w, 0 ≤ g w) (v : V) (hv : 0 ≤ g v) :
    collision (grad γ b) g false v ≤
      ENNReal.ofReal A * ENNReal.ofReal
        (g v * ((1 + ‖v‖) * mass g + firstMoment g)) := by
  let f : V → ℝ := fun w =>
    g v * ((1 + ‖v‖) * g w + ‖w‖ * g w)
  have hf : Integrable f :=
    ((hi.const_mul (1 + ‖v‖)).add hj).const_mul (g v)
  have hf0 : 0 ≤ᵐ[volume] f := by
    filter_upwards [hn] with w hw
    change 0 ≤ g v * ((1 + ‖v‖) * g w + ‖w‖ * g w)
    positivity
  have he : (∫ w, f w) =
      g v * ((1 + ‖v‖) * mass g + firstMoment g) := by
    dsimp only [f, mass, firstMoment]
    rw [integral_const_mul, integral_add (hi.const_mul (1 + ‖v‖)) hj,
      integral_const_mul]
  have hne : ∀ᵐ w : V, w ≠ v := by
    simp [ae_iff]
  rw [← he, ofReal_integral_eq_lintegral_ofReal hf hf0,
    ← loss_lintegral_const_mul]
  unfold collision grad
  apply lintegral_mono_ae
  filter_upwards [hn, hne] with w hw hwv
  have hz : v - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwv)
  have hc : 0 ≤ ‖v - w‖ ^ γ * (g v * g w) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hv hw)
  have hbound : ‖v - w‖ ^ γ * (g v * g w) ≤ f w := by
    calc
      _ ≤ (1 + ‖v‖ + ‖w‖) * (g v * g w) :=
        mul_le_mul_of_nonneg_right (loss_power_bound h0 h1 v w)
          (mul_nonneg hv hw)
      _ = f w := by
        dsimp only [f]
        ring
  calc
    _ = ENNReal.ofReal (‖v - w‖ ^ γ * (g v * g w)) *
        (∫⁻ σ : Direction,
          ENNReal.ofReal (b (inner ℝ (v - w) σ.val / ‖v - w‖)) ∂angular) := by
      rw [← loss_lintegral_const_mul]
      apply lintegral_congr_ae
      filter_upwards with σ
      rw [← ENNReal.ofReal_mul hc]
      exact congrArg ENNReal.ofReal
        (mul_right_comm (‖v - w‖ ^ γ)
          (b (inner ℝ (v - w) σ.val / ‖v - w‖)) (g v * g w))
    _ ≤ ENNReal.ofReal (‖v - w‖ ^ γ * (g v * g w)) * ENNReal.ofReal A :=
      mul_le_mul_of_nonneg_left (hb (v - w) hz) (by positivity)
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (f w) := by
      rw [mul_comm, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ha]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound ha)

end Matter
end

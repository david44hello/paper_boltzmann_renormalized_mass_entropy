-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem stream_bound {w χ : Gas} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ x, ‖fderiv ℝ w x‖ ≤ C / r)
    (hc : ∀ v, |χ v| ≤ 1) (hs : ∀ v, r ≤ ‖v‖/2 → χ v = 0)
    (x v : V) :
    |fderiv ℝ w x v * χ v| ≤ 2*C := by
  by_cases h : r ≤ ‖v‖ / 2
  · rw [hs v h, mul_zero, abs_zero]
    linarith
  · have hv : ‖v‖ ≤ 2 * r := by linarith [not_le.mp h]
    have hhd : ‖fderiv ℝ w x‖ * r ≤ C := (le_div_iff₀ hr).mp (hd x)
    have h1 : |fderiv ℝ w x v| ≤ ‖fderiv ℝ w x‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_opNorm (fderiv ℝ w x) v
    have h2 : ‖fderiv ℝ w x‖ * ‖v‖ ≤ ‖fderiv ℝ w x‖ * (2 * r) :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    have h3 : ‖fderiv ℝ w x‖ * (2 * r) = 2 * (‖fderiv ℝ w x‖ * r) := by ring
    have h4 : |fderiv ℝ w x v| ≤ 2 * C := by linarith
    calc |fderiv ℝ w x v * χ v|
        = |fderiv ℝ w x v| * |χ v| := abs_mul _ _
      _ ≤ |fderiv ℝ w x v| * 1 := mul_le_mul_of_nonneg_left (hc v) (abs_nonneg _)
      _ = |fderiv ℝ w x v| := mul_one _
      _ ≤ 2 * C := h4

theorem vanish_stream {w : ℕ → Gas} (hw : ∀ x, ∀ᶠ n in atTop, w n x = 1 ∧
    fderiv ℝ (w n) x = 0) (x v : V) :
    ∀ᶠ n in atTop, w n x * w n v = 1 ∧ fderiv ℝ (w n) x v * w n v = 0 := by
  filter_upwards [hw x, hw v] with n hx hv
  simp [hx.1, hx.2, hv.1]
end Matter
end

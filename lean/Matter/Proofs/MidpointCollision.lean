-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem scaled_midpoint {χ : Gas} {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ x y : V, |χ (x+y) + χ (x-y) - 2*χ x| ≤ C * ‖y‖^2)
    (v w : V) (σ : Direction) (r : ℝ) (hr : 0 < r) :
    χ (r⁻¹ • left v w σ) + χ (r⁻¹ • right v w σ) -
        χ (r⁻¹ • v) - χ (r⁻¹ • w) ≤ C * (‖v-w‖^2/r^2) := by
  let a : ℝ := r⁻¹ * (2 : ℝ)⁻¹
  have ha : 0 ≤ a := by
    unfold a
    positivity
  have ha2 : a * 2 = r⁻¹ := by
    unfold a
    ring
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hn (u : V) : ‖a • u‖ = a * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have hv : a • (v + w) + a • (v - w) = r⁻¹ • v := by
    rw [← smul_add, show v + w + (v - w) = (2 : ℝ) • v by
      rw [two_smul]
      abel, smul_smul, ha2]
  have hw : a • (v + w) - a • (v - w) = r⁻¹ • w := by
    rw [← smul_sub, show v + w - (v - w) = (2 : ℝ) • w by
      rw [two_smul]
      abel, smul_smul, ha2]
  have hl : a • (v + w) + a • (‖v - w‖ • σ.val) =
      r⁻¹ • left v w σ := by
    rw [← smul_add, left, smul_smul]
  have hright : a • (v + w) - a • (‖v - w‖ • σ.val) =
      r⁻¹ • right v w σ := by
    rw [← smul_sub, right, smul_smul]
  have hin := hh (a • (v + w)) (a • (v - w))
  have hout := hh (a • (v + w)) (a • (‖v - w‖ • σ.val))
  rw [hv, hw, hn] at hin
  rw [hl, hright, hn, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), hσ, mul_one] at hout
  have hnonneg : 0 ≤ C * (a * ‖v - w‖) ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  calc
    _ ≤ 4 * (C * (a * ‖v - w‖) ^ 2) := by
      linarith only [(abs_le.mp hout).2, (abs_le.mp hin).1, hnonneg]
    _ = C * (‖v-w‖^2/r^2) := by
      simp only [a, div_eq_mul_inv, ← inv_pow]
      ring

theorem outgoing_scaled (v w : V) (σ τ : Direction) :
    ‖left v w σ - left v w τ‖ = (‖v-w‖/2) * ‖σ.val - τ.val‖ ∧
    ‖right v w σ - right v w τ‖ = (‖v-w‖/2) * ‖σ.val - τ.val‖ := by
  have hl : left v w σ - left v w τ =
      (‖v - w‖ / 2) • (σ.val - τ.val) := by
    unfold left
    module
  have hr : right v w σ - right v w τ =
      (‖v - w‖ / 2) • (τ.val - σ.val) := by
    unfold right
    module
  have hs (u : V) : ‖(‖v - w‖ / 2) • u‖ = (‖v - w‖ / 2) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  constructor
  · rw [hl, hs]
  · rw [hr, hs, norm_sub_rev τ.val σ.val]

end Matter
end

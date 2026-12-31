-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem position_gradient {w : Gas} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ x, ‖fderiv ℝ w x‖ ≤ C/r)
    (hb : ∀ x, |w x| ≤ 1) (hz : ∀ x, r ≤ ‖x‖/2 → w x = 0)
    (he : ∀ x v : V, fderiv ℝ (posWeight w) x v =
      2 * inner ℝ x v * (w x)^2 + ‖x‖^2 * (2*w x*fderiv ℝ w x v))
    (x v : V) :
    fderiv ℝ (posWeight w) x v ≤ posWeight w x + (1+2*C)^2*‖v‖^2 := by
  by_cases h : r ≤ ‖x‖ / 2
  · rw [he x v, posWeight, hz x h]
    calc
      2 * inner ℝ x v * 0 ^ 2 + ‖x‖ ^ 2 * (2 * 0 * fderiv ℝ w x v) = 0 := by ring
      _ ≤ ‖x‖ ^ 2 * 0 ^ 2 + (1 + 2 * C) ^ 2 * ‖v‖ ^ 2 := by positivity
  · have hx : ‖x‖ ≤ 2 * r := by linarith [not_le.mp h]
    have hinner : inner ℝ x v ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
    have hderiv : |fderiv ℝ w x v| ≤ (C / r) * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ w x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg v))
    have hw2 : (w x) ^ 2 ≤ |w x| := by
      rw [← sq_abs (w x), sq]
      have h1 : |w x| * |w x| ≤ |w x| * 1 :=
        mul_le_mul_of_nonneg_left (hb x) (abs_nonneg (w x))
      rwa [mul_one] at h1
    have hterm1 : 2 * inner ℝ x v * (w x) ^ 2 ≤ 2 * (‖x‖ * |w x|) * ‖v‖ := by
      calc
        2 * inner ℝ x v * (w x) ^ 2
            ≤ 2 * (‖x‖ * ‖v‖) * (w x) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith [hinner]) (sq_nonneg (w x))
        _ ≤ 2 * (‖x‖ * ‖v‖) * |w x| :=
              mul_le_mul_of_nonneg_left hw2 (by positivity)
        _ = 2 * (‖x‖ * |w x|) * ‖v‖ := by ring
    have hwf : w x * fderiv ℝ w x v ≤ |w x| * ((C / r) * ‖v‖) := by
      calc
        w x * fderiv ℝ w x v
            ≤ |w x * fderiv ℝ w x v| := le_abs_self _
        _ = |w x| * |fderiv ℝ w x v| := abs_mul _ _
        _ ≤ |w x| * ((C / r) * ‖v‖) := mul_le_mul_of_nonneg_left hderiv (abs_nonneg _)
    have hxr : ‖x‖ * (C / r) ≤ 2 * C := by
      calc
        ‖x‖ * (C / r) ≤ (2 * r) * (C / r) :=
          mul_le_mul_of_nonneg_right hx (div_nonneg hC hr.le)
        _ = 2 * C * (r * r⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = 2 * C * 1 := by rw [mul_inv_cancel₀ (ne_of_gt hr)]
        _ = 2 * C := by ring
    have hterm2 : ‖x‖ ^ 2 * (2 * w x * fderiv ℝ w x v) ≤ 2 * (‖x‖ * |w x|) * (2 * C * ‖v‖) := by
      calc
        ‖x‖ ^ 2 * (2 * w x * fderiv ℝ w x v)
            = (2 * ‖x‖ ^ 2) * (w x * fderiv ℝ w x v) := by ring
        _ ≤ (2 * ‖x‖ ^ 2) * (|w x| * ((C / r) * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hwf (by positivity)
        _ = (2 * (‖x‖ * |w x|) * ‖v‖) * (‖x‖ * (C / r)) := by ring
        _ ≤ (2 * (‖x‖ * |w x|) * ‖v‖) * (2 * C) :=
              mul_le_mul_of_nonneg_left hxr (by positivity)
        _ = 2 * (‖x‖ * |w x|) * (2 * C * ‖v‖) := by ring
    have hsq : 2 * (‖x‖ * |w x|) * ((1 + 2 * C) * ‖v‖) ≤
        ‖x‖ ^ 2 * (w x) ^ 2 + (1 + 2 * C) ^ 2 * ‖v‖ ^ 2 := by
      have h0 : 0 ≤ (‖x‖ * |w x| - (1 + 2 * C) * ‖v‖) ^ 2 := sq_nonneg _
      have hexp : (‖x‖ * |w x| - (1 + 2 * C) * ‖v‖) ^ 2 =
          ‖x‖ ^ 2 * |w x| ^ 2 - 2 * (‖x‖ * |w x|) * ((1 + 2 * C) * ‖v‖) +
            (1 + 2 * C) ^ 2 * ‖v‖ ^ 2 := by ring
      rw [sq_abs (w x)] at hexp
      linarith
    rw [he x v, posWeight]
    calc
      2 * inner ℝ x v * (w x) ^ 2 + ‖x‖ ^ 2 * (2 * w x * fderiv ℝ w x v)
          ≤ 2 * (‖x‖ * |w x|) * ‖v‖ + 2 * (‖x‖ * |w x|) * (2 * C * ‖v‖) :=
            add_le_add hterm1 hterm2
      _ = 2 * (‖x‖ * |w x|) * ((1 + 2 * C) * ‖v‖) := by ring
      _ ≤ ‖x‖ ^ 2 * (w x) ^ 2 + (1 + 2 * C) ^ 2 * ‖v‖ ^ 2 := hsq
end Matter
end

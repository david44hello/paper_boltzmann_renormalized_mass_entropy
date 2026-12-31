-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem choose_cost_scale {D W Z : ℝ} (hd : 0 ≤ D) (hw : 0 ≤ W)
    (h : ∀ ε : ℝ, 0 < ε → Z ≤ (2 + 2/ε) * (4*D) + ε * W) :
    Z ≤ 8 * D + 9 * Real.sqrt (W * D) := by
  by_cases hd' : D = 0
  · subst D
    simp only [mul_zero, Real.sqrt_zero, zero_add]
    by_contra! hz
    have hp : 0 < W + 1 := by linarith
    have hp' : 0 < Z / (W+1) := div_pos hz hp
    have h' := h _ hp'
    have he := div_mul_cancel₀ Z hp.ne'
    simp only [mul_zero, zero_add] at h'
    linarith
  have hd0 : 0 < D := lt_of_le_of_ne hd (Ne.symm hd')
  by_cases hw' : W = 0
  · subst W
    simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero]
    by_contra! hz
    let ε := 16*D/(Z-8*D)
    have hp : 0 < ε := by unfold ε; exact div_pos (by positivity) (sub_pos.mpr hz)
    have h' := h _ hp
    rw [mul_zero, add_zero] at h'
    have he : 2/ε * (4*D) = (Z-8*D)/2 := by
      unfold ε
      have hz' := (sub_pos.mpr hz).ne'
      field_simp
      <;> ring
    rw [add_mul, he] at h'
    linarith
  have hw0 : 0 < W := lt_of_le_of_ne hw (Ne.symm hw')
  let m := Real.sqrt (W * D)
  have hp : 0 < m := by unfold m; positivity
  have hs : m^2 = W * D := Real.sq_sqrt (by positivity)
  have h' := h (m/W) (by positivity)
  have he : 2/(m/W) * (4*D) = 8 * m := by
    field_simp
    <;> nlinarith
  rw [add_mul, he, div_mul_cancel₀ _ hw'] at h'
  change Z ≤ 8 * D + 9 * m
  linarith
end Matter
end

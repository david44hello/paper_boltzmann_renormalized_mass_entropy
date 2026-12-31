-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem mass_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (massApprox n) (1 / (1 + (x/((n:ℝ)+1))^2)) x := by
  have h := ((hasDerivAt_id' x).div_const ((n:ℝ)+1)).arctan.const_mul ((n:ℝ)+1)
  unfold massApprox
  convert h using 1
  field_simp

theorem mass_approx (n : ℕ) :
    Allowed (massApprox n) ∧ massApprox n 0 = 0 ∧
    (∀ x, |massApprox n x| ≤ |x|) ∧ (∀ x, |deriv (massApprox n) x| ≤ 1) := by
  have hz : massApprox n 0 = 0 := by simp [massApprox]
  have hd (x : ℝ) : |deriv (massApprox n) x| ≤ 1 := by
    rw [(mass_deriv n x).deriv, abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨⟨?_, 2*((n:ℝ)+1), ?_⟩, hz, ?_, hd⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun r => (mass_deriv n r).differentiableAt, ?_⟩
    rw [show deriv (massApprox n) = fun r => 1 / (1 + (r/((n:ℝ)+1))^2)
      from funext fun r => (mass_deriv n r).deriv]
    exact continuous_const.div (continuous_const.add ((continuous_id.div_const _).pow 2))
      (fun r => by dsimp; positivity)
  · intro x hx
    rw [(mass_deriv n x).deriv, abs_of_pos (by positivity), ← mul_div_assoc, mul_one,
      div_le_iff₀ (by positivity)]
    let m := (n:ℝ)+1
    have hm : 1 ≤ m := by unfold m; simp
    have hx' : m*(x/m) = x := mul_div_cancel₀ x (by linarith : m ≠ 0)
    change 1 + x ≤ 2*m*(1 + (x/m)^2)
    nlinarith only [hm, hx', mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (x/m-1)),
      mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (x/m)), hx]
  · intro x
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => (mass_deriv n r).differentiableAt)
      (fun r _ => by rw [Real.norm_eq_abs]; exact hd r : ∀ r ∈ (univ : Set ℝ),
        ‖deriv (massApprox n) r‖ ≤ 1) (mem_univ 0) (mem_univ x)
    simpa only [hz, sub_zero, Real.norm_eq_abs, one_mul] using h

theorem mass_approx_limit (x : ℝ) :
    Tendsto (fun n => massApprox n x) atTop (𝓝 x) ∧
    Tendsto (fun n => deriv (massApprox n) x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => x / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  constructor
  · by_cases hx : x = 0
    · simp [hx, massApprox]
    have hne : Tendsto (fun n : ℕ => x / ((n:ℝ)+1)) atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hlim, Eventually.of_forall fun n => div_ne_zero hx (by positivity)⟩
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)).comp hne
    simp only [slope_fun_def_field, Function.comp_def, Real.arctan_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at h
    have hc := h.const_mul x
    rw [mul_one] at hc
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    unfold massApprox
    field_simp
  · simp_rw [fun n => (mass_deriv n x).deriv]
    have h : Tendsto (fun n : ℕ => 1 / (1 + (x/((n:ℝ)+1))^2)) atTop
        (𝓝 (1/(1+(0:ℝ)^2))) := tendsto_const_nhds.div
          (tendsto_const_nhds.add (hlim.pow 2)) (by norm_num)
    norm_num at h
    simpa using h
end Matter
end

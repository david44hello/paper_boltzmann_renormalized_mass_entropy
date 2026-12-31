-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem twice_child_sub (ε : ℝ) (v w : V) (σ : Direction) :
    (2 : ℝ) • (child ε v w σ - v) =
      (w - v) + ‖w - v‖ • (ε • σ.val) := by
  unfold child
  rw [norm_sub_rev v w, smul_sub, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, two_smul]
  abel

private theorem far_inner_nonneg {ε : ℝ} {v w : V} {σ : Direction}
    (hs : ‖ε • σ.val‖ = 1) (hw : far ε v w σ) :
    0 ≤ inner ℝ (w - v) (ε • σ.val) := by
  have h : 2 * ‖w - v‖ ^ 2 ≤
      ‖(w - v) + ‖w - v‖ • (ε • σ.val)‖ ^ 2 := by
    rw [← twice_child_sub ε v w σ, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    unfold far at hw
    rw [norm_sub_rev v w] at hw
    linarith only [hw]
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (norm_nonneg (w - v)), hs, mul_one] at h
  by_cases hz : w - v = 0
  · simp [hz]
  · apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    rw [mul_zero]
    linarith only [h]

private theorem shifted_distance (n m s : V) (hs : ‖s‖ = 1)
    (hn : 0 ≤ inner ℝ n s) (hm : ‖m‖ ≤ ‖n‖) :
    ‖n - m‖ ≤ 2 * ‖(n + ‖n‖ • s) - (m + ‖m‖ • s)‖ := by
  let t := ‖n‖ - ‖m‖
  have ht : 0 ≤ t := sub_nonneg.mpr hm
  have hinc : ‖n‖ ≤ ‖n + t • s‖ := by
    rw [← sq_le_sq₀ (norm_nonneg n) (norm_nonneg (n + t • s)),
      norm_add_sq_real, real_inner_smul_right]
    linarith only [mul_nonneg ht hn, sq_nonneg ‖t • s‖]
  have hbound : t ≤ ‖n + t • s - m‖ := by
    have h := norm_add_le (n + t • s - m) m
    rw [sub_add_cancel] at h
    change ‖n‖ - ‖m‖ ≤ _
    linarith only [h, hinc]
  have heq : (n + ‖n‖ • s) - (m + ‖m‖ • s) =
      n + t • s - m := by
    dsimp [t]
    rw [sub_smul]
    abel
  rw [heq]
  calc
    ‖n - m‖ = ‖(n + t • s - m) - t • s‖ := by
      rw [show (n + t • s - m) - t • s = n - m by abel]
    _ ≤ ‖n + t • s - m‖ + ‖t • s‖ := norm_sub_le _ _
    _ ≤ 2 * ‖n + t • s - m‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht, hs, mul_one]
      linarith only [hbound]

private theorem child_inverse_ordered {ε : ℝ} {v w y : V} {σ : Direction}
    (hs : ‖ε • σ.val‖ = 1) (hw : far ε v w σ)
    (hwy : ‖y - v‖ ≤ ‖w - v‖) :
    dist w y ≤ 4 * dist (child ε v w σ) (child ε v y σ) := by
  have h := shifted_distance (w - v) (y - v) (ε • σ.val) hs
    (far_inner_nonneg hs hw) hwy
  have hcancel (p q : V) : (p - v) - (q - v) = p - q := by
    abel
  rw [← twice_child_sub ε v w σ, ← twice_child_sub ε v y σ,
    ← smul_sub, hcancel w y, hcancel (child ε v w σ) (child ε v y σ),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [h]

theorem child_inverse {ε : ℝ} (he : ε = 1 ∨ ε = -1) (v : V) (σ : Direction) :
    ∀ w, far ε v w σ → ∀ y, far ε v y σ →
      dist w y ≤ 4 * dist (child ε v w σ) (child ε v y σ) := by
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hs : ‖ε • σ.val‖ = 1 := by
    rcases he with rfl | rfl <;> simp [hσ]
  intro w hw y hy
  rcases le_total ‖y - v‖ ‖w - v‖ with h | h
  · exact child_inverse_ordered hs hw h
  · rw [dist_comm w y, dist_comm (child ε v w σ) (child ε v y σ)]
    exact child_inverse_ordered hs hy h

end Matter
end

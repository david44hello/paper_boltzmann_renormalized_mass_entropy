-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance
public import Matter.Proofs.ChildDistance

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

private theorem mid_inner_bound {ε : ℝ} {v w : V} {σ : Direction}
    (he : ε = 1 ∨ ε = -1) (hw : mid v w σ) :
    -‖w - v‖ / 2 ≤ inner ℝ (w - v) (ε • σ.val) := by
  by_cases h : v = w
  · simp [h]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold mid project at hw
  rw [abs_div,abs_norm,div_le_iff₀ hn] at hw
  rw [norm_sub_rev, show w - v = -(v-w) by abel,inner_neg_left,real_inner_smul_right]
  rcases he with rfl|rfl <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2]

private theorem shifted_distance (n m s : V) (hs : ‖s‖ = 1)
    (hn : -‖n‖ / 2 ≤ inner ℝ n s) (hm : ‖m‖ ≤ ‖n‖) :
    ‖n - m‖ ≤ 4 * ‖(n + ‖n‖ • s) - (m + ‖m‖ • s)‖ := by
  let t := ‖n‖ - ‖m‖
  have ht : 0 ≤ t := sub_nonneg.mpr hm
  have hinc : ‖n‖ - t/2 ≤ ‖n + t • s‖ := by
    have htn : t ≤ ‖n‖ := sub_le_self _ (norm_nonneg _)
    rw [← sq_le_sq₀ (by linarith : 0 ≤ ‖n‖ - t/2) (norm_nonneg (n+t • s)),
      norm_add_sq_real, real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht,hs]
    linarith only [mul_le_mul_of_nonneg_left hn ht,sq_nonneg t]
  have hbound : t/2 ≤ ‖n + t • s - m‖ := by
    have h := norm_add_le (n + t • s - m) m
    rw [sub_add_cancel] at h
    unfold t at *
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
    _ ≤ 4 * ‖n + t • s - m‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht, hs, mul_one]
      linarith only [hbound,ht]

private theorem child_inverse_ordered {ε : ℝ} {v w y : V} {σ : Direction}
    (hs : ‖ε • σ.val‖ = 1) (he : ε = 1 ∨ ε = -1) (hw : mid v w σ)
    (hwy : ‖y - v‖ ≤ ‖w - v‖) :
    dist w y ≤ 8 * dist (child ε v w σ) (child ε v y σ) := by
  have h := shifted_distance (w - v) (y - v) (ε • σ.val) hs
    (mid_inner_bound he hw) hwy
  have hcancel (p q : V) : (p - v) - (q - v) = p - q := by
    abel
  rw [← twice_child_sub ε v w σ, ← twice_child_sub ε v y σ,
    ← smul_sub, hcancel w y, hcancel (child ε v w σ) (child ε v y σ),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [h]

theorem wide_inverse {ε : ℝ} (he : ε = 1 ∨ ε = -1) (v : V) (σ : Direction)
    (x : V) (hx : mid v x σ) (y : V) (hy : mid v y σ) :
    dist x y ≤ 8 * dist (child ε v x σ) (child ε v y σ) := by
  have hs : ‖ε • σ.val‖ = 1 := by
    have hσ : ‖σ.val‖ = 1 := by simpa using σ.property
    rcases he with rfl|rfl <;> simp [hσ]
  rcases le_total ‖y - v‖ ‖x - v‖ with h|h
  · exact child_inverse_ordered hs he hx h
  · rw [dist_comm x y, dist_comm (child ε v x σ) (child ε v y σ)]
    exact child_inverse_ordered hs he hy h
end Matter
end

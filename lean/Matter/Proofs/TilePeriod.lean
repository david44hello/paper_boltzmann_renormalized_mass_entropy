-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip
public import Matter.Proofs.RampDerivative

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem add_move_apply (y : V) (k : Brick) (i : Fin 3) :
    (y + move k) i = y i + if k i then (-1 : ℝ) else 0 := by
  simp [move]

private theorem tile1_sum {t : ℝ} (hlo : -(1 / 4 : ℝ) ≤ t) (hhi : t ≤ 5 / 4) :
    ∑ b : Bool, tile1 (t + if b then (-1 : ℝ) else 0) = 1 := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by
    ext b; cases b <;> simp
  rw [huniv, Finset.sum_pair (by simp : (false : Bool) ≠ true)]
  have hfalse : t + (if (false : Bool) then (-1 : ℝ) else 0) = t := by simp
  have htrue : t + (if (true : Bool) then (-1 : ℝ) else 0) = t - 1 := by
    simp [sub_eq_add_neg]
  rw [hfalse, htrue]
  unfold tile1
  have h1 : ramp (1 / 4) (1 / 2) (t + 1) = 1 :=
    ramp_eq_one (by norm_num) (by linarith)
  have h0 : ramp (1 / 4) (1 / 2) (t - 1) = 0 :=
    ramp_eq_zero (by norm_num) (by linarith)
  have hm : t - 1 + 1 = t := by ring
  rw [hm, h1, h0]
  ring

private theorem tile_sum_of_bounds {y : V}
    (hy : ∀ i : Fin 3, -(1 / 4 : ℝ) ≤ y i ∧ y i ≤ 5 / 4) :
    ∑ k : Brick, tile (y + move k) = 1 := by
  calc
    ∑ k : Brick, tile (y + move k)
        = ∑ k : Fin 3 → Bool, ∏ i : Fin 3, tile1 (y i + if k i then (-1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold tile
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [add_move_apply]
    _ = ∏ i : Fin 3, ∑ b : Bool, tile1 (y i + if b then (-1 : ℝ) else 0) := by
          rw [Fintype.prod_sum]
    _ = 1 := Finset.prod_eq_one fun i _ => tile1_sum (hy i).1 (hy i).2

theorem tile_sum {x : V} (hx : x ∈ cube) :
    ∀ᶠ y in 𝓝 x, ∑ k : Brick, tile (y + move k) = 1 := by
  simp only [cube, mem_setOf_eq, mem_Ico] at hx
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
  refine tile_sum_of_bounds fun i => ?_
  have hdist : ‖y - x‖ < 1 / 4 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hy
  have hcoord : |y i - x i| ≤ ‖y - x‖ := by
    have h := PiLp.norm_apply_le (y - x) i
    have hsub : (y - x) i = y i - x i := by simp
    rw [hsub, Real.norm_eq_abs] at h
    exact h
  have habs : -(1 / 4 : ℝ) < y i - x i ∧ y i - x i < 1 / 4 :=
    abs_lt.mp (lt_of_le_of_lt hcoord hdist)
  exact ⟨by linarith [(hx i).1, habs.1], by linarith [(hx i).2, habs.2]⟩
end Matter
end

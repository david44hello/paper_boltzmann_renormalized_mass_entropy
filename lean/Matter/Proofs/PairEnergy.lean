-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem incidence_distances (v w : V) (σ : Direction) :
    ‖left v w σ - v‖^2 + ‖left v w σ - w‖^2 = ‖v-w‖^2 ∧
    ‖right v w σ - w‖ = ‖left v w σ - v‖ ∧
    ‖right v w σ - v‖ = ‖left v w σ - w‖ := by
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [dist_zero_right] using (Metric.mem_sphere.mp σ.property)
  let z : V := ‖v - w‖ • σ.val
  have hz : ‖z‖ = ‖v - w‖ := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one]
  have hlv : left v w σ - v = (2 : ℝ)⁻¹ • (z - (v - w)) := by
    unfold left z
    module
  have hlw : left v w σ - w = (2 : ℝ)⁻¹ • (z + (v - w)) := by
    unfold left z
    module
  have hr : right v w σ = v + w - left v w σ := by
    unfold right left
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [hlv, hlw, norm_smul, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ (2 : ℝ)⁻¹ by positivity),
      mul_pow, mul_pow, norm_sub_sq_real, norm_add_sq_real, hz]
    ring
  · rw [hr, show v + w - left v w σ - w = -(left v w σ - v) by abel,
      norm_neg]
  · rw [hr, show v + w - left v w σ - v = -(left v w σ - w) by abel,
      norm_neg]

theorem good_sum {x y u v a b d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a^2+b^2 = d^2) :
    min (x*u + y*v) (x*v + y*u) ≤ (if d^2 ≤ 2*a^2 then x*u+y*v else 0) +
      (if d^2 ≤ 2*b^2 then x*v+y*u else 0) := by
  by_cases ha : d^2 ≤ 2*a^2
  · rw [if_pos ha]
    refine (min_le_left _ _).trans (le_add_of_nonneg_right ?_)
    split
    · positivity
    · exact le_rfl
  · have hb : d^2 ≤ 2*b^2 := by linarith
    rw [if_neg ha, if_pos hb, zero_add]
    exact min_le_right _ _

end Matter
end

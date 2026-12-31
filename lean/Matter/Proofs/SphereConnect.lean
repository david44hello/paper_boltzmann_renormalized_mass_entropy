-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem on_unit_sphere {f : Direction → ℝ} {δ : ℝ} (hd : 0 < δ)
    (he : ∀ x y : Direction, ‖x.val - y.val‖ < δ → f x = f y) :
    ∀ x y, f x = f y := by
  have hr : 1 < Module.rank ℝ V :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [V])
  let : PreconnectedSpace Direction :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr (0:V) 1)
  have hl : IsLocallyConstant f := by
    intro s
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    have h : ‖y.val - x.val‖ < δ := by
      rw [← dist_eq_norm]
      exact hy
    exact (show f y ∈ s by rw [he _ _ h]; exact hx)
  exact hl.apply_eq_of_preconnectedSpace
end Matter
end

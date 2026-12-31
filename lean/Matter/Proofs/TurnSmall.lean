-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

open Submodule
open scoped Pointwise

private def axis (u : V) := reflection (ℝ ∙ u)

private theorem axis_bisect (x y : V) (h : ‖x‖ = ‖y‖) :
    axis (x+y) x = y := by
  have h' := reflection_sub (v := x) (w := -y) (by simpa using h)
  rw [sub_neg_eq_add,reflection_orthogonal_apply,neg_inj] at h'
  exact h'

theorem nearby_turn {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → ‖x-y‖ < ε →
      ∃ R : Rotation, smallTurn δ R ∧ R x = y := by
  let S : Set V := {x | ‖x‖ ∈ Icc (1:ℝ) 3}
  have hs : IsCompact S := by
    apply (isCompact_closedBall (0:V) 3).of_isClosed_subset
    · exact isClosed_Icc.preimage continuous_norm
    · exact fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2)
  let F : Phase → V := fun p => axis p.1 p.2
  have hf : ContinuousOn F (S ×ˢ Metric.sphere (0:V) 1) := by
    intro p hp
    have he : ‖p.1‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp.1.1)
    apply ContinuousAt.continuousWithinAt
    have hF : F = fun q : Phase =>
        (2:ℕ) • (inner ℝ q.1 q.2 / (‖q.1‖^2)) • q.1 - q.2 := by
      ext1 q
      simp only [F,axis,reflection_singleton_apply]
      simp
    rw [hF]
    fun_prop (disch := positivity)
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((hs.prod (isCompact_sphere (0:V) 1)).uniformContinuousOn_of_continuous hf) δ hd
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro x y hx hy hxy
  let A := axis (x+x)
  let B := axis (x+y)
  refine ⟨A.trans B,?_,?_⟩
  · intro u hu
    have hn : ‖x+x‖ = 2 := by
      rw [← two_smul ℝ x, norm_smul, hx, mul_one, Real.norm_eq_abs]
      norm_num
    have ha : ‖x+y-(x+x)‖ = ‖x-y‖ := by
      rw [add_sub_add_left_eq_sub,norm_sub_rev]
    have h₁ : x+x ∈ S := by change ‖x+x‖ ∈ Icc (1:ℝ) 3; rw [hn]; norm_num
    have h₂ : x+y ∈ S := by
      have h₃ := abs_norm_sub_norm_le (x+y) (x+x)
      rw [hn,ha] at h₃
      have hh := lt_min_iff.mp hxy
      exact ⟨by linarith [(abs_le.mp h₃).1,hh.2],by linarith [(abs_le.mp h₃).2,hh.2]⟩
    have hm : A u ∈ Metric.sphere (0:V) 1 := by simpa using hu
    have hd' : dist (x+y,A u) (x+x,A u) < ε := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, ha]
      exact max_lt (lt_min_iff.mp hxy).1 hε
    have hh := h (x+y,A u) ⟨h₂,hm⟩ (x+x,A u) ⟨h₁,hm⟩ hd'
    change dist (B (A u)) (A (A u)) < δ at hh
    have ha' : A (A u) = u := reflection_reflection (ℝ ∙ (x+x)) u
    rw [ha', dist_eq_norm] at hh
    exact hh
  · change B (A x) = y
    rw [show A x = x from axis_bisect x x rfl]
    exact axis_bisect x y (hx.trans hy.symm)
end Matter
end

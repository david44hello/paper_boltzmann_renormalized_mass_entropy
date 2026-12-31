-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma window_deriv_bound {φ : Gas} (hd : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ v, ‖iteratedFDeriv ℝ 2 φ v‖ ≤ C := by
  have hcont : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hd.continuous_iteratedFDeriv (by norm_num)
  have hcompact : HasCompactSupport (iteratedFDeriv ℝ 2 φ) := by
    apply HasCompactSupport.iteratedFDeriv
    exact hc
  have hK : IsCompact (tsupport (iteratedFDeriv ℝ 2 φ)) := hcompact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 C, fun v => ?_⟩
  by_cases hv : iteratedFDeriv ℝ 2 φ v = 0
  · rw [hv, norm_zero]
    exact le_max_left _ _
  · have hs : v ∈ Function.support (iteratedFDeriv ℝ 2 φ) := hv
    exact (hC v (subset_closure hs)).trans (le_max_right _ _)

private lemma window_of_properties {φ : Gas} {r : ℝ}
    (hrad : ∀ v w, ‖v‖ = ‖w‖ → φ v = φ w)
    (hd : ContDiff ℝ 2 φ)
    (hrange : ∀ v, φ v ∈ Icc 0 1)
    (hin : ∀ v, ‖v‖ ≤ r → φ v = 1)
    (hout : ∀ v, 2*r ≤ ‖v‖ → φ v = 0) :
    Window φ r := by
  have hc : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    refine (isCompact_closedBall (0 : V) (2*r)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hv (hout v h.le)
  obtain ⟨C, hC⟩ := window_deriv_bound hd hc
  refine ⟨⟨hrad, hd, max 1 C, ?_⟩, hrange, hin, hout⟩
  intro v
  constructor
  · rw [abs_of_nonneg (hrange v).1]
    exact (hrange v).2.trans (le_max_left _ _)
  · exact (hC v).trans (le_max_right _ _)

theorem exists_window : ∃ χ : Gas, Window χ 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let q : V → ℝ := fun v => (‖v‖ ^ 2 + 2) / 3
  have hq : ContDiff ℝ 2 q := by
    have hid : ContDiff ℝ 2 (fun v : V => v) := contDiff_id
    have hs : ContDiff ℝ 2 (fun v : V => ‖v‖ ^ 2) := by
      first
      | exact hid.norm_sq
      | exact contDiff_norm_sq
      | simp_rw [← real_inner_self_eq_norm_sq]
        first
        | exact hid.inner ℝ hid
        | exact hid.inner hid
    dsimp only [q]
    simp_rw [div_eq_mul_inv]
    exact (hs.add contDiff_const).mul contDiff_const
  have hb : ContDiff ℝ 2 (fun t : ℝ => b t) := by
    apply b.contDiff
  have hdist (v : V) : dist (q v) 0 = (‖v‖ ^ 2 + 2) / 3 := by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact abs_of_nonneg (by dsimp [q]; positivity)
  refine ⟨fun v => b (q v), window_of_properties ?_ ?_ ?_ ?_ ?_⟩
  · intro v w hvw
    simp only [q, hvw]
  · exact hb.comp hq
  · intro v
    constructor
    · apply b.nonneg
    · apply b.le_one
  · intro v hv
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, hdist]
    change (‖v‖ ^ 2 + 2) / 3 ≤ 1
    have hv2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith
  · intro v hv
    apply b.zero_of_le_dist
    rw [hdist]
    change (2 : ℝ) ≤ (‖v‖ ^ 2 + 2) / 3
    have hv2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 * 1) hv 2
    linarith

theorem scale_window {χ : Gas} (h : Window χ 1) {r : ℝ} (hr : 0 < r) :
    Window (fun v => χ (r⁻¹ • v)) r := by
  have hnorm (v : V) : ‖r⁻¹ • v‖ = ‖v‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      div_eq_mul_inv, mul_comm]
  have ha : ContDiff ℝ 2 (fun v : V => r⁻¹ • v) := by
    fun_prop
  refine window_of_properties ?_ ?_ ?_ ?_ ?_
  · intro v w hvw
    apply h.regular.1
    rw [hnorm, hnorm, hvw]
  · exact h.regular.2.1.comp ha
  · intro v
    exact h.range _
  · intro v hv
    apply h.inner
    rw [hnorm, div_le_iff₀ hr, one_mul]
    exact hv
  · intro v hv
    apply h.outer
    rw [hnorm, mul_one, le_div_iff₀ hr]
    exact hv

end Matter
end

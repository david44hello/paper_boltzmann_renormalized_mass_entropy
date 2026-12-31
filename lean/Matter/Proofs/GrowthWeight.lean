-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.WindowBuild

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

def cut (r : ℝ) (v : V) : ℝ := Real.smoothTransition (2 - 2 * ‖v‖^2 / r^2)
def weight (r : ℝ) (v : V) : ℝ :=
  cut r v * (Real.sqrt (1 + ‖v‖^2 / (r^4)^2) - 1)

variable {r : ℝ}

theorem cut_range (r : ℝ) (v : V) : cut r v ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cut_anti {v w : V} (h : ‖v‖ ≤ ‖w‖) (r : ℝ) : cut r w ≤ cut r v := by
  apply Real.smoothTransition.monotone
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]) (sq_nonneg _)) _

theorem cut_inner (hr : 0 < r) (v : V) (hv : ‖v‖ ≤ r/2) : cut r v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 2 * ‖v‖^2 / r^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2, sq_nonneg r]
  linarith

theorem weight_outer (hr : 0 < r) (v : V) (hv : r ≤ ‖v‖) : weight r v = 0 := by
  have hh : 2 ≤ 2 * ‖v‖^2 / r^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hr.le hv 2]
  unfold weight cut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

@[simp] theorem weight_zero (r : ℝ) : weight r 0 = 0 := by simp [weight]

theorem weight_nn (r : ℝ) (v : V) : 0 ≤ weight r v := by
  refine mul_nonneg (cut_range r v).1 (sub_nonneg.mpr ?_)
  exact Real.one_le_sqrt.mpr (by exact le_add_of_nonneg_right (by positivity))

theorem weight_lower (hr : 0 < r) (v : V) {l : ℝ} (hl : l ∈ Icc 0 (cut r v)) :
    l * (‖v‖ / r^4) - 1 ≤ weight r v := by
  have hu : ‖v‖ / r^4 ≤ Real.sqrt (1 + ‖v‖^2 / (r^4)^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    exact le_add_of_nonneg_left zero_le_one
  have hs := mul_le_mul hl.2 hu (by positivity) (cut_range _ _).1
  unfold weight
  linarith only [hs, (cut_range r v).2]

theorem weight_upper (hr : 0 < r) (v : V) : weight r v ≤ cut r v * (‖v‖ / r^4) := by
  apply mul_le_mul_of_nonneg_left _ (cut_range _ _).1
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [← div_pow]
  nlinarith only [show 0 ≤ ‖v‖ / r^4 by positivity]

theorem weight_bound (hr : 0 < r) (v : V) : weight r v ≤ ‖v‖ / r^4 :=
  (weight_upper hr v).trans (mul_le_of_le_one_left (by positivity) (cut_range _ _).2)

theorem weight_max (hr : 0 < r) (v : V) : weight r v ≤ r ^ (-3 : ℝ) := by
  by_cases hv : r ≤ ‖v‖
  · rw [weight_outer hr v hv]
    positivity
  refine (weight_bound hr v).trans ((div_le_div_of_nonneg_right
    (le_of_not_ge hv) (by positivity : 0 ≤ r^4)).trans ?_)
  rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
  exact le_of_eq (by field_simp)

theorem weight_smooth (r : ℝ) : ContDiff ℝ 2 (weight r) := by
  have hn : ContDiff ℝ 2 (fun v : V => ‖v‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have hc : ContDiff ℝ 2 (cut r) := by
    have h : ContDiff ℝ 2 Real.smoothTransition :=
      Real.smoothTransition.contDiff (n := 2)
    exact h.comp (show ContDiff ℝ 2 (fun v : V => 2 - 2 * ‖v‖^2 / r^2) by fun_prop)
  have hs : ContDiff ℝ 2 (fun v : V => Real.sqrt (1 + ‖v‖^2 / (r^4)^2)) := by
    apply ContDiff.sqrt
    · fun_prop
    · intro v
      positivity
  exact hc.mul (hs.sub contDiff_const)

theorem weight_test (hr : 0 < r) : RadialTest (weight r) := by
  have hc : HasCompactSupport (weight r) := by
    change IsCompact (closure (Function.support (weight r)))
    refine (isCompact_closedBall (0 : V) r).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h => hv (weight_outer hr v h)
  have hd : Continuous (iteratedFDeriv ℝ 2 (weight r)) :=
    (weight_smooth r).continuous_iteratedFDeriv (by norm_num)
  have hk : HasCompactSupport (iteratedFDeriv ℝ 2 (weight r)) :=
    hc.iteratedFDeriv 2
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport (iteratedFDeriv ℝ 2 (weight r))) from hk).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨fun v w he => by simp only [weight, cut, he], weight_smooth _, max (r ^ (-3:ℝ)) C,
    fun v => ⟨?_, ?_⟩⟩
  · rw [abs_of_nonneg (weight_nn _ _)]
    exact (weight_max hr v).trans (le_max_left ..)
  · by_cases hv : iteratedFDeriv ℝ 2 (weight r) v = 0
    · rw [hv, norm_zero]
      exact le_max_of_le_left (by positivity)
    exact (hC v (subset_closure (show v ∈ Function.support (iteratedFDeriv ℝ 2 (weight r)) from hv))).trans (le_max_right ..)

end Growth

end Matter
end

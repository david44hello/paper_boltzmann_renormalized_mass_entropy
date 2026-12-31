-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxRate
public import Matter.Proofs.ApproxInitial
public import Matter.Proofs.GrowthWeight

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

def rad (n : ℕ) := (n:ℝ)+1
def cap (n : ℕ) (v : V) := e v * Growth.cut (rad n) v

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem cap_nn (n : ℕ) (v : V) : 0 ≤ cap n v :=
  mul_nonneg (e_nn _) (Growth.cut_range _ _).1

theorem cap_le (n : ℕ) (v : V) : cap n v ≤ e v :=
  mul_le_of_le_one_right (e_nn _) (Growth.cut_range _ _).2

theorem cap_mono : Monotone cap := by
  intro n m h v
  apply mul_le_mul_of_nonneg_left _ (e_nn v)
  apply Real.smoothTransition.monotone
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (rad_pos _))
    (pow_le_pow_left₀ (rad_pos _).le (by unfold rad; gcongr) 2)

theorem cap_outer (n : ℕ) (v : V) (hv : rad n ≤ ‖v‖) : cap n v = 0 := by
  have hh : 2 ≤ 2 * ‖v‖^2 / (rad n)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (rad_pos _))]
    linarith only [pow_le_pow_left₀ (rad_pos n).le hv 2]
  unfold cap Growth.cut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem cap_event (v : V) : ∀ᶠ n in atTop, cap n v = e v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * ‖v‖))] with n hn
  rw [cap,Growth.cut_inner (rad_pos _) _ (by unfold rad; linarith),mul_one]

@[simp] theorem cap_zero (n : ℕ) : cap n 0 = 0 := by simp [cap]

theorem cap_test (n : ℕ) : RadialTest (cap n) := by
  have hn : ContDiff ℝ 2 (fun v : V => ‖v‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have hd : ContDiff ℝ 2 (cap n) := by
    have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
    exact hn.mul (hs.comp (show ContDiff ℝ 2
      (fun v : V => 2 - 2 * ‖v‖^2 / (rad n)^2) by fun_prop))
  have hc : HasCompactSupport (cap n) := by
    change IsCompact (closure (Function.support (cap n)))
    refine (isCompact_closedBall (0 : V) (rad n)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h => hv (cap_outer n v h)
  have hdd : Continuous (iteratedFDeriv ℝ 2 (cap n)) :=
    hd.continuous_iteratedFDeriv (by norm_num)
  have hk : HasCompactSupport (iteratedFDeriv ℝ 2 (cap n)) := hc.iteratedFDeriv 2
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport (iteratedFDeriv ℝ 2 (cap n))) from hk
    ).exists_bound_of_continuousOn hdd.continuousOn
  refine ⟨fun v w he => by simp only [cap,e,Growth.cut,he],hd,max ((rad n)^2) C,fun v => ⟨?_,?_⟩⟩
  · rw [abs_of_nonneg (cap_nn _ _)]
    apply le_max_of_le_left
    rcases le_total (rad n) ‖v‖ with hv | hv
    · rw [cap_outer _ _ hv]; exact sq_nonneg _
    exact (cap_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  · by_cases hv : iteratedFDeriv ℝ 2 (cap n) v = 0
    · rw [hv, norm_zero]; exact le_max_of_le_left (sq_nonneg _)
    exact (hC v (subset_closure (show v ∈ Function.support (iteratedFDeriv ℝ 2 (cap n))
      from hv))).trans (le_max_right ..)

theorem cap_probes : ∃ C, ∀ n, Probe (cap n) C := by
  obtain ⟨C,hC,hb⟩ := midpoint_bound (cap_test 0)
  refine ⟨C,fun n => ?_⟩
  obtain ⟨_,hc,M,hM⟩ := cap_test n
  refine ⟨hc.continuous,⟨M,fun v => (hM v).1⟩,hC,?_⟩
  have hp := rad_pos n
  have hscale (x : V) : cap n x = (rad n)^2 * cap 0 ((rad n)⁻¹ • x) := by
    have he : ‖(rad n)⁻¹ • x‖ = ‖x‖ / rad n := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),div_eq_mul_inv,mul_comm]
    simp only [cap,Growth.cut,e,he,show rad 0 = 1 by simp [rad],one_pow,div_one,div_pow]
    rw [← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hp).ne']
  have hmid (x y : V) : |cap n (x+y) + cap n (x-y) - 2*cap n x| ≤ C * ‖y‖^2 := by
    have h := hb ((rad n)⁻¹ • x) ((rad n)⁻¹ • y)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at h
    rw [hscale,hscale,hscale,smul_add,smul_sub,
      mul_left_comm (2:ℝ) ((rad n)^2),← mul_add,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by field_simp)
  exact fun x => absolute_midpoint hC hmid x.1.1 x.1.2 x.2

end Approx

end Matter
end

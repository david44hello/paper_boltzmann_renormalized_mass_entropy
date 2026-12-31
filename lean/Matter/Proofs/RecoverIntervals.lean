-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverLeg

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

def cutInterval (a b : ℝ) (n : ℕ) (z : ℝ) :=
  Real.smoothTransition (1 + ((n:ℝ)+1)*(z-a)) *
  Real.smoothTransition (1 + ((n:ℝ)+1)*(b-z))

theorem cut_smooth (a b : ℝ) (n : ℕ) : ContDiff ℝ 2 (cutInterval a b n) := by
  have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  exact (hc.comp (show ContDiff ℝ 2 (fun z : ℝ => 1 + ((n:ℝ)+1)*(z-a)) by fun_prop)).mul
    (hc.comp (show ContDiff ℝ 2 (fun z : ℝ => 1 + ((n:ℝ)+1)*(b-z)) by fun_prop))

theorem cut_scale (a b : ℝ) (n : ℕ) : ScaleTest (cutInterval a b n) := by
  refine ⟨(cut_smooth _ _ _).continuous.measurable, fun z =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  intro z
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem cut_test (a b : ℝ) (n : ℕ) : RadialTest (weigh (cutInterval a b n)) := by
  let f := weigh (cutInterval a b n)
  let R := |b| + 2
  have hn : ContDiff ℝ 2 e := by
    unfold e
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have hd : ContDiff ℝ 2 f := hn.mul ((cut_smooth a b n).comp hn)
  have ho (v : V) (hv : R ≤ ‖v‖) : f v = 0 := by
    have h : b - e v ≤ -1 := by
      unfold R at hv
      unfold e
      nlinarith [le_abs_self b,abs_nonneg b]
    unfold f weigh cutInterval
    rw [Real.smoothTransition.zero_of_nonpos
      (show 1 + ((n:ℝ)+1)*(b-e v) ≤ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) n]),
      mul_zero,mul_zero]
  have hc : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    refine (isCompact_closedBall (0 : V) R).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    intro v hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_ge fun h => hv (ho v h)
  have hdd : Continuous (iteratedFDeriv ℝ 2 f) := hd.continuous_iteratedFDeriv (by norm_num)
  have hk : IsCompact (tsupport (iteratedFDeriv ℝ 2 f)) := hc.iteratedFDeriv 2
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hdd.continuousOn
  refine ⟨fun v w h => by simp only [weigh,e,h],hd,max (R^2) C,?_⟩
  intro v
  change |f v| ≤ _ ∧ ‖iteratedFDeriv ℝ 2 f v‖ ≤ _
  constructor
  · apply le_max_of_le_left
    rcases le_total R ‖v‖ with hv|hv
    · rw [ho v hv,abs_zero]; exact sq_nonneg _
    have hs := cut_scale a b n
    rw [abs_of_nonneg (show 0 ≤ f v from mul_nonneg (e_nn _) (hs.nn _))]
    exact (mul_le_of_le_one_right (e_nn v) (hs.upper _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  · by_cases hv : iteratedFDeriv ℝ 2 f v = 0
    · rw [hv,norm_zero]; exact le_max_of_le_left (sq_nonneg _)
    exact (hC v (subset_closure (show v ∈ Function.support (iteratedFDeriv ℝ 2 f)
      from hv))).trans (le_max_right ..)

theorem cut_event (a b z : ℝ) : ∀ᶠ n in atTop, cutInterval a b n z =
    (Icc a b).indicator (fun _ => (1:ℝ)) z := by
  by_cases h : z ∈ Icc a b
  · exact Eventually.of_forall fun n => by
      unfold cutInterval
      rw [indicator_of_mem h,Real.smoothTransition.one_of_one_le
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h.1))),
        Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (sub_nonneg.mpr h.2))),one_mul]
  rw [indicator_of_notMem h]
  have haux (x : ℝ) (hx : x < 0) :
      ∀ᶠ n : ℕ in atTop, Real.smoothTransition (1+((n:ℝ)+1)*x) = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (-x)))]
      with n hn
    have hh := (div_le_iff₀ (neg_pos.mpr hx)).mp hn
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  rcases not_and_or.mp (show ¬ (a ≤ z ∧ z ≤ b) from h) with h'|h'
  · filter_upwards [haux (z-a) (by linarith)] with n hn
    rw [cutInterval,hn,zero_mul]
  · filter_upwards [haux (b-z) (by linarith)] with n hn
    rw [cutInterval,hn,mul_zero]

theorem cut_lim (a b : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ z, cutInterval a b n z ∂ν) atTop (𝓝 (ν.real (Icc a b))) := by
  rw [← integral_indicator_one measurableSet_Icc]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (cut_scale a b n).meas.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => ae_of_all _ fun z => (abs_of_nonneg ((cut_scale a b n).nn z)).trans_le
      ((cut_scale a b n).upper z)
  · exact ae_of_all _ fun z => tendsto_const_nhds.congr'
      ((cut_event a b z).mono fun _ he => he.symm)

end Recover

end Matter
end

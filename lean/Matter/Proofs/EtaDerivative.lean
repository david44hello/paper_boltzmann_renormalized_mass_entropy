-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Clip
public import Matter.Regularization

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem eta_exp_bounds (n : ℕ) :
    Real.exp (-(n:ℝ)) ≤ Real.exp n := by
  exact Real.exp_le_exp.mpr (neg_le_self (by positivity))

private theorem eta_log_bound (n : ℕ) (r : ℝ) :
    |Real.log (clip (Real.exp (-(n:ℝ))) (Real.exp n) r)| ≤ (n:ℝ) := by
  have hlo : Real.exp (-(n:ℝ)) ≤
      clip (Real.exp (-(n:ℝ))) (Real.exp n) r :=
    le_max_left _ _
  have hhi : clip (Real.exp (-(n:ℝ))) (Real.exp n) r ≤ Real.exp n :=
    max_le (eta_exp_bounds n) (min_le_left _ _)
  have hp := (Real.exp_pos _).trans_le hlo
  apply abs_le.mpr
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp hhi

private theorem etaSlope_continuous (n : ℕ) : Continuous (etaSlope n) := by
  unfold etaSlope clip
  refine continuous_const.add (Continuous.log ?_ ?_)
  · exact continuous_const.max (continuous_const.min continuous_id)
  · intro r
    exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _))

theorem etaPrim_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (etaPrim n) (etaSlope n r) r := by
  have hc := etaSlope_continuous n
  unfold etaPrim
  refine intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r) ?_ hc.continuousAt
  exact hc.stronglyMeasurableAtFilter volume (𝓝 r)

private theorem etaTest_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (etaTest n) (etaSlope n r - (1 + (n:ℝ))) r := by
  have hl : HasDerivAt (fun s : ℝ => (1 + (n:ℝ)) * s) (1 + (n:ℝ)) r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul (1 + (n:ℝ))
  exact (etaPrim_hasDerivAt n r).sub hl

theorem eta_cutoff (n : ℕ) : Allowed (etaTest n) ∧ etaTest n 0 = 0 ∧
    ∀ r, deriv (etaTest n) r =
      Real.log (clip (Real.exp (-(n:ℝ))) (Real.exp n) r) - n := by
  have hd (r : ℝ) : deriv (etaTest n) r =
      Real.log (clip (Real.exp (-(n:ℝ))) (Real.exp n) r) - n := by
    rw [(etaTest_hasDerivAt n r).deriv, etaSlope]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, hd⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun r => (etaTest_hasDerivAt n r).differentiableAt, ?_⟩
    have heq : deriv (etaTest n) = fun r => etaSlope n r - (1 + (n:ℝ)) :=
      funext fun r => (etaTest_hasDerivAt n r).deriv
    rw [heq]
    exact (etaSlope_continuous n).sub continuous_const
  · refine ⟨(1 + Real.exp n) * (2 * (n:ℝ)), ?_⟩
    intro r _
    rw [hd r]
    rcases le_total r (Real.exp n) with h | h
    · have hb := abs_le.mp (eta_log_bound n r)
      have hn : 0 ≤ (n:ℝ) := by positivity
      refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · rw [clip, min_eq_left h, max_eq_right (eta_exp_bounds n),
        Real.log_exp, sub_self, abs_zero, mul_zero]
      positivity
  · simp [etaTest, etaPrim]

theorem eta_primitive_bound (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    |etaPrim n r| ≤ (1 + (n:ℝ)) * r := by
  have h : ‖∫ s in (0:ℝ)..r, etaSlope n s‖ ≤
      (1 + (n:ℝ)) * |r - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s _
    rw [Real.norm_eq_abs, etaSlope]
    exact (abs_add_le _ _).trans
      (add_le_add (le_of_eq abs_one) (eta_log_bound n s))
  simpa only [etaPrim, Real.norm_eq_abs, sub_zero, abs_of_nonneg hr] using h

end Matter
end

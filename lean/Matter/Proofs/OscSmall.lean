-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma osc_radius (a δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < δ ∧ ρ < 1 ∧
      ρ ≤ (Real.exp 1)⁻¹ ∧
      -Real.log ρ = Real.exp (a + (n : ℝ) * (2 * Real.pi)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (-Real.log δ) - a)
  let u := a + (n : ℝ) * (2 * Real.pi)
  have hmul : (n : ℝ) ≤ (n : ℝ) * (2 * Real.pi) :=
    le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith [Real.pi_gt_three])
  have hu : max 0 (-Real.log δ) < u := by
    dsimp [u]
    linarith
  have hu0 : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu
  have huδ : -Real.log δ < u := lt_of_le_of_lt (le_max_right _ _) hu
  have hexp := Real.add_one_le_exp u
  refine ⟨n, Real.exp (-Real.exp u), Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · calc
      Real.exp (-Real.exp u) < Real.exp (Real.log δ) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ
  · calc
      Real.exp (-Real.exp u) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [Real.log_exp, neg_neg]

private lemma osc_log_four : Real.log 4 ≤ 2 := by
  have h := Real.add_one_le_exp (Real.log 2)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [show (4 : ℝ) = 2 * 2 by norm_num,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

private lemma osc_sin_half (x : ℝ) (hx : Real.pi / 6 ≤ x)
    (hx' : x ≤ Real.pi / 2) : (1 / 2 : ℝ) ≤ Real.sin x := by
  rw [← Real.sin_pi_div_six]
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hx'⟩ hx

private lemma osc_sin_band (n : ℕ) (t : ℝ)
    (ht : Real.exp (Real.pi / 6 + (n : ℝ) * (2 * Real.pi)) ≤ t)
    (ht' : t ≤ 4 * Real.exp (Real.pi / 6 + (n : ℝ) * (2 * Real.pi))) :
    (1 / 2 : ℝ) ≤ Real.sin (Real.log t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlo := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hlo
  have hhi := Real.log_le_log ht0 ht'
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos _).ne',
    Real.log_exp] at hhi
  let y := Real.log t - (n : ℝ) * (2 * Real.pi)
  have hy : Real.log t = y + (n : ℝ) * (2 * Real.pi) :=
    (sub_add_cancel _ _).symm
  have hylo : Real.pi / 6 ≤ y := by
    dsimp [y]
    linarith only [hlo]
  have hyhi : y ≤ 5 * Real.pi / 6 := by
    dsimp [y]
    linarith only [hhi, osc_log_four, Real.pi_gt_three]
  rw [hy, Real.sin_add_nat_mul_two_pi]
  by_cases h : y ≤ Real.pi / 2
  · exact osc_sin_half y hylo h
  · rw [← Real.sin_pi_sub y]
    exact osc_sin_half (Real.pi - y) (by linarith) (by linarith)

theorem osc_small : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧ osc r = r := by
  intro δ hδ
  obtain ⟨n, r, hr, hrδ, _, hcut, hlog⟩ :=
    osc_radius (Real.pi / 2 + Real.pi) δ hδ
  refine ⟨r, hr, hrδ, ?_⟩
  rw [osc, if_pos hcut, one_div r, Real.log_inv, hlog, Real.log_exp,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two,
    neg_neg, Real.rpow_one]

theorem osc_large : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ ∧ ρ < 1 ∧
    ∀ r ∈ Icc (ρ^4) ρ, ρ ^ (-(1/2:ℝ)) ≤ osc r := by
  intro δ hδ
  obtain ⟨n, ρ, hρ, hρδ, hρ1, hcut, hlog⟩ :=
    osc_radius (Real.pi / 6) δ hδ
  refine ⟨ρ, hρ, hρδ, hρ1, ?_⟩
  intro r hr
  obtain ⟨hρr, hrρ⟩ := hr
  have hr0 : 0 < r := lt_of_lt_of_le (pow_pos hρ 4) hρr
  have hlo : -Real.log ρ ≤ -Real.log r :=
    neg_le_neg (Real.log_le_log hr0 hrρ)
  have hhi : -Real.log r ≤ 4 * (-Real.log ρ) := by
    have h := Real.log_le_log (pow_pos hρ 4) hρr
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (Real.log (-Real.log r)) := by
    apply osc_sin_band n (-Real.log r)
    · rw [← hlog]
      exact hlo
    · rw [← hlog]
      exact hhi
  have hnonneg : 0 ≤ -Real.log r := by
    apply le_trans _ hlo
    rw [hlog]
    exact (Real.exp_pos _).le
  rw [osc, if_pos (hrρ.trans hcut), one_div r, Real.log_inv,
    Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hr0, Real.exp_le_exp]
  calc
    Real.log ρ * (-(1 / 2 : ℝ)) = (-Real.log ρ) * (1 / 2) := by ring
    _ ≤ (-Real.log r) * Real.sin (Real.log (-Real.log r)) :=
      mul_le_mul hlo hsin (by norm_num) hnonneg
    _ = Real.log r * (-Real.sin (Real.log (-Real.log r))) := by ring

end Matter
end

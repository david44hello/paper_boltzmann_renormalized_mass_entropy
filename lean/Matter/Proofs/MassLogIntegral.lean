-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem kernel_log_integral {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) :
    (∫⁻ z in Icc 0 m, ENNReal.ofReal (5 + 4 * Real.log (1 / z))) =
      ENNReal.ofReal (9 * m - 4 * (m * Real.log m)) := by
  have hfn : ∀ z : ℝ, 5 + 4 * Real.log (1 / z) = 5 - 4 * Real.log z := by
    intro z
    rw [one_div, Real.log_inv]
    ring
  simp_rw [hfn]
  have hres : volume.restrict (Icc (0 : ℝ) m) = volume.restrict (Ioc 0 m) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hres]
  have hint : IntervalIntegrable (fun z : ℝ => 5 - 4 * Real.log z) volume 0 m :=
    IntervalIntegrable.sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_log'.const_mul 4)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 m)] fun z : ℝ => 5 - 4 * Real.log z := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => ?_
    show 0 ≤ 5 - 4 * Real.log z
    have hlog : Real.log z ≤ 0 := by
      have h1 : Real.log z ≤ Real.log 1 := Real.log_le_log hz.1 (hz.2.trans hu)
      simpa using h1
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le (le_of_lt hm)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_log'.const_mul 4)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_log]
  simp only [smul_eq_mul, Real.log_zero, zero_mul, mul_zero, sub_zero, add_zero]
  ring

theorem kernel_log_small :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ m ∈ Icc 0 δ, 9 * m - 4 * (m * Real.log m) ≤ 1/8 := by
  refine ⟨1 / 10000, by norm_num, by norm_num, fun m hm => ?_⟩
  rcases eq_or_lt_of_le hm.1 with rfl | hmpos
  · simp only [Real.log_zero, mul_zero, sub_zero]
    norm_num
  · have h64m : 0 < (64 * m)⁻¹ := inv_pos.mpr (by linarith)
    have h1 : Real.log (64 * m)⁻¹ + 1 ≤ (64 * m)⁻¹ := by
      have h := Real.add_one_le_exp (Real.log (64 * m)⁻¹)
      rwa [Real.exp_log h64m] at h
    have h2 : Real.log 64 + 1 ≤ 64 := by
      have h := Real.add_one_le_exp (Real.log 64)
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 64)] at h
    have h3 : Real.log (64 * m)⁻¹ = -(Real.log 64 + Real.log m) := by
      rw [Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hmpos)]
    have h4 : -Real.log m ≤ 62 + (64 * m)⁻¹ := by linarith
    have h5 : -(m * Real.log m) ≤ m * (62 + (64 * m)⁻¹) := by
      have h5' := mul_le_mul_of_nonneg_left h4 (le_of_lt hmpos)
      rwa [mul_neg] at h5'
    have h6 : m * (64 * m)⁻¹ = 1 / 64 := by
      rw [eq_div_iff (by norm_num : (64 : ℝ) ≠ 0)]
      calc
        m * (64 * m)⁻¹ * 64 = (64 * m) * (64 * m)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < 64 * m))
    have h7 : m * (62 + (64 * m)⁻¹) = 62 * m + 1 / 64 := by
      rw [mul_add, h6]
      ring
    have hmle : m ≤ 1 / 10000 := hm.2
    linarith

end Matter
end

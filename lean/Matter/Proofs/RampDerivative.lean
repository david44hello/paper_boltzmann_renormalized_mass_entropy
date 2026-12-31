-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem ramp_contDiff (a δ : ℝ) : ContDiff ℝ 1 (ramp a δ) := by
  have h0 : ContDiff ℝ 1 Real.smoothTransition := by
    first
      | exact Real.smoothTransition.contDiff (n := 1)
      | exact_mod_cast Real.smoothTransition.contDiff (n := 1)
  have hl : ContDiff ℝ 1 (fun u : ℝ => (u - a) / δ) := by
    first
      | exact (contDiff_id.sub contDiff_const).div_const δ
      | fun_prop
  exact h0.comp hl

private theorem ramp_monotone {a δ : ℝ} (hd : 0 < δ) : Monotone (ramp a δ) := by
  intro x y hxy
  have h : (x - a) / δ ≤ (y - a) / δ :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  exact Real.smoothTransition.monotone h

theorem ramp_eq_zero {a δ u : ℝ} (hd : 0 < δ) (hu : u ≤ a) :
    ramp a δ u = 0 := by
  have h : (u - a) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  exact Real.smoothTransition.zero_of_nonpos h

theorem ramp_eq_one {a δ u : ℝ} (hd : 0 < δ) (hu : a + δ ≤ u) :
    ramp a δ u = 1 := by
  have h : 1 ≤ (u - a) / δ := (one_le_div hd).2 (by linarith)
  exact Real.smoothTransition.one_of_one_le h

private theorem ramp_deriv_eq_zero {a δ u : ℝ} (hd : 0 < δ)
    (hu : u ∉ Icc a (a + δ)) : deriv (ramp a δ) u = 0 := by
  by_cases h : u < a
  · have he : ramp a δ =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with v hv
      have hv' : v < a := hv
      exact ramp_eq_zero hd hv'.le
    rw [he.deriv_eq]
    simp
  · have h2 : a + δ < u := by
      by_contra h3
      exact hu ⟨not_lt.1 h, not_lt.1 h3⟩
    have he : ramp a δ =ᶠ[𝓝 u] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h2] with v hv
      have hv' : a + δ < v := hv
      exact ramp_eq_one hd hv'.le
    rw [he.deriv_eq]
    simp

theorem ramp_derivative {a δ T : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) (ht : a+δ ≤ T) :
    Continuous (deriv (ramp a δ)) ∧
    (∀ u, 0 ≤ deriv (ramp a δ) u) ∧
    (∀ u, u ∉ Icc a (a+δ) → deriv (ramp a δ) u = 0) ∧
    (∫ u in Icc 0 T, deriv (ramp a δ) u) = 1 := by
  have hC := contDiff_one_iff_deriv.1 (ramp_contDiff a δ)
  have hT : (0 : ℝ) ≤ T := by linarith
  refine ⟨hC.2, fun u => (ramp_monotone hd).deriv_nonneg,
    fun u hu => ramp_deriv_eq_zero hd hu, ?_⟩
  have hI : (∫ u in (0 : ℝ)..T, deriv (ramp a δ) u) = ramp a δ T - ramp a δ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hC.1 x)
      (hC.2.intervalIntegrable 0 T)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT, hI,
    ramp_eq_one hd ht, ramp_eq_zero hd ha, sub_zero]
end Matter
end

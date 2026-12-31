-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma gibbs_pointwise {x y t a c : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hlog : Real.log y = a - c * t)
    (hne : x ≠ y) :
    (a + 1) * x - c * (t * x) - y < x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp only [mul_zero, sub_zero, zero_sub, zero_mul]
    exact neg_lt_zero.mpr hy
  have hne' : x / y ≠ 1 := by
    intro h
    apply hne
    simpa only [one_mul] using (div_eq_iff hy.ne').mp h
  have h : x / y - 1 < x / y * Real.log (x / y) := by
    exact Real.self_sub_one_lt_mul_log (div_pos hx' hy).le hne'
  rw [Real.log_div hx'.ne' hy.ne', hlog] at h
  have h' := mul_lt_mul_of_pos_right h hy
  rw [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul,
    mul_right_comm (x / y), div_mul_cancel₀ _ hy.ne'] at h'
  linarith only [h']

/-- At equal energy, strictly increasing the mass above that of a centered Gaussian
whose peak is at least 1/e strictly increases the entropy integral, if finite. -/
theorem strict_gibbs {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g e : α → ℝ) (a c : ℝ)
    (hg : ∀ᵐ v ∂μ, 0 < g v ∧ Real.log (g v) = a - c * e v)
    (ha : -1 ≤ a) (hf : ∀ᵐ v ∂μ, 0 ≤ f v)
    (hi : Integrable f μ) (hj : Integrable g μ)
    (hei : Integrable (fun v => e v * f v) μ)
    (hej : Integrable (fun v => e v * g v) μ)
    (he : (∫ v, e v * f v ∂μ) = ∫ v, e v * g v ∂μ)
    (hm : (∫ v, g v ∂μ) < ∫ v, f v ∂μ)
    (hH : Integrable (fun v => f v * Real.log (f v)) μ) :
    (∫ v, g v * Real.log (g v) ∂μ) < ∫ v, f v * Real.log (f v) ∂μ := by
  let L : α → ℝ := fun v => (a + 1) * f v - c * (e v * f v) - g v
  have hL₀ : Integrable (fun v => (a + 1) * f v - c * (e v * f v)) μ :=
    (hi.const_mul (a + 1)).sub (hei.const_mul c)
  have hL : Integrable L μ := hL₀.sub hj
  let D : α → ℝ := fun v => f v * Real.log (f v) - L v
  have hD : Integrable D μ := hH.sub hL
  have hDnonneg : 0 ≤ᵐ[μ] D := by
    filter_upwards [hf, hg] with v hv gv
    change 0 ≤ f v * Real.log (f v) -
      ((a + 1) * f v - c * (e v * f v) - g v)
    apply sub_nonneg.mpr
    by_cases h : f v = g v
    · rw [h, gv.2]
      exact le_of_eq (by ring)
    · exact (gibbs_pointwise hv gv.1 gv.2 h).le
  have hDpos : 0 < ∫ v, D v ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hDnonneg) ?_
    intro hz
    have hd : D =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hDnonneg hD).mp hz.symm
    have hfg : f =ᵐ[μ] g := by
      filter_upwards [hf, hg, hd] with v hv gv dv
      by_contra h
      have hpos : 0 < D v :=
        sub_pos.mpr (gibbs_pointwise hv gv.1 gv.2 h)
      exact hpos.ne' dv
    exact hm.ne (integral_congr_ae hfg.symm)
  have hstrict : (∫ v, L v ∂μ) < ∫ v, f v * Real.log (f v) ∂μ := by
    dsimp only [D] at hDpos
    rw [integral_sub hH hL] at hDpos
    exact sub_pos.mp hDpos
  have hG : (∫ v, g v * Real.log (g v) ∂μ) =
      ∫ v, a * g v - c * (e v * g v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg] with v gv
    rw [gv.2]
    ring
  refine lt_of_le_of_lt ?_ hstrict
  dsimp only [L]
  rw [hG, integral_sub (hj.const_mul a) (hej.const_mul c),
    integral_sub hL₀ hj,
    integral_sub (hi.const_mul (a + 1)) (hei.const_mul c)]
  simp only [integral_const_mul, he]
  have ha' : 0 ≤ a + 1 := by linarith
  have hmass := mul_nonneg ha' (sub_nonneg.mpr hm.le)
  linarith only [hmass]

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private def oscCore (x : ℝ) : ℝ :=
  x * Real.sin (Real.log x)

private def oscPhase (x : ℝ) : ℝ :=
  oscCore (max 1 x)

private theorem oscCore_hasDerivAt (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt oscCore (Real.sin (Real.log x) + Real.cos (Real.log x)) x := by
  have hx0 : x ≠ 0 := by linarith
  unfold oscCore
  convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0).sin using 1 <;>
    first | rfl | (field_simp <;> ring)

private theorem oscCore_bound (x : ℝ) :
    ‖Real.sin (Real.log x) + Real.cos (Real.log x)‖ ≤ (3 / 2 : ℝ) := by
  rw [Real.norm_eq_abs]
  generalize Real.log x = t
  have hs : (Real.sin t + Real.cos t) ^ 2 ≤ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - Real.cos t)]
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (Real.sin t + Real.cos t + 1)]
  · nlinarith [sq_nonneg (Real.sin t + Real.cos t - 1)]

private theorem oscPhase_bound {x y : ℝ} (hxy : x ≤ y) :
    |oscPhase y - oscPhase x| ≤ (3 / 2 : ℝ) * (y - x) := by
  have hs : Convex ℝ (Ici (1 : ℝ)) := by
    apply convex_Ici
  have hd : ∀ z ∈ Ici (1 : ℝ), HasDerivWithinAt oscCore
      (Real.sin (Real.log z) + Real.cos (Real.log z)) (Ici 1) z :=
    fun z hz => (oscCore_hasDerivAt z hz).hasDerivWithinAt
  have hLip : ‖oscCore (max 1 y) - oscCore (max 1 x)‖ ≤
      (3 / 2 : ℝ) * ‖max 1 y - max 1 x‖ := by
    apply hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    · exact fun z _ => oscCore_bound z
    · exact le_max_left _ _
    · exact le_max_left _ _
  have hle : max 1 x ≤ max 1 y :=
    max_le (le_max_left _ _) (hxy.trans (le_max_right _ _))
  have hdiff : max 1 y - max 1 x ≤ y - x := by
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith [le_max_left (1 : ℝ) x]
    · linarith [le_max_right (1 : ℝ) x]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_left hdiff (by norm_num))

private theorem oscPhase_continuous : Continuous oscPhase := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  have hm : ContinuousAt (fun t : ℝ => max 1 t) x :=
    continuousAt_const.max continuousAt_id
  exact (oscCore_hasDerivAt (max 1 x) (le_max_left _ _)).continuousAt.comp hm

private theorem osc_eq_exp {r : ℝ} (hr : 0 < r) :
    osc r = Real.exp (oscPhase (-Real.log r)) := by
  have hcut : r ≤ (Real.exp 1)⁻¹ ↔ 1 ≤ -Real.log r := by
    rw [← Real.exp_neg, ← Real.log_le_log_iff hr (Real.exp_pos _), Real.log_exp]
    constructor <;> intro h <;> linarith
  by_cases h : r ≤ (Real.exp 1)⁻¹
  · rw [osc, if_pos h, oscPhase, oscCore, max_eq_right (hcut.mp h),
      Real.rpow_def_of_pos hr, one_div, Real.log_inv]
    congr 1
    ring
  · have hh : -Real.log r ≤ 1 := (not_le.mp (mt hcut.mpr h)).le
    rw [osc, if_neg h, oscPhase, oscCore, max_eq_left hh]
    simp

theorem osc_power_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a ^ (3 / 2 : ℝ) * osc a ≤ b ^ (3 / 2 : ℝ) * osc b ∧
    b ^ (-(3 / 2 : ℝ)) * osc b ≤ a ^ (-(3 / 2 : ℝ)) * osc a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  obtain ⟨hlo, hhi⟩ := abs_le.mp (oscPhase_bound (neg_le_neg hlog))
  constructor <;>
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
      osc_eq_exp ha, osc_eq_exp hb, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp] <;>
    linarith

theorem osc_shape :
    ContinuousOn osc (Ioi 0) ∧ (∀ r > 0, 0 < osc r) ∧ (∀ r ≥ 1, osc r = 1) ∧
    MonotoneOn (fun r : ℝ => r ^ (3/2:ℝ) * osc r) (Ioc 0 1) ∧
    AntitoneOn (fun r : ℝ => r ^ (-(3/2:ℝ)) * osc r) (Ioc 0 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) := by
      intro r hr
      change 0 < r at hr
      exact (Real.continuousAt_log hr.ne').continuousWithinAt
    have hc : ContinuousOn (fun r => Real.exp (oscPhase (-Real.log r))) (Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (oscPhase_continuous.comp_continuousOn hlog.neg)
    exact hc.congr fun r hr => osc_eq_exp hr
  · intro r hr
    rw [osc_eq_exp hr]
    exact Real.exp_pos _
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have h : -Real.log r ≤ 1 := by
      linarith [Real.log_nonneg hr]
    rw [osc_eq_exp hr0, oscPhase, oscCore, max_eq_left h]
    simp
  · intro a ha b _ hab
    exact (osc_power_bounds ha.1 hab).1
  · intro a ha b _ hab
    exact (osc_power_bounds ha.1 hab).2

end Matter
end

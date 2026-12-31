-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.FlightODE
public import Matter.Proofs.Thin

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

/-! # Signed transport along one line -/
def Forward (c a b : ℝ) : Prop := (0 < c ∧ a ≤ b) ∨ (c < 0 ∧ b ≤ a)

structure Moving (a b c : ℝ) (r p l : ℝ → ℝ) : Prop where
  rate : IntervalIntegrable r volume a b
  gain : IntervalIntegrable p volume a b
  regular : AbsolutelyContinuousOnInterval l a b
  ode : ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt l ((p x - r x * l x)/c) x

variable {a b c x y : ℝ} {r p l : ℝ → ℝ}

lemma Forward.ne (h : Forward c a b) : c ≠ 0 := h.elim (·.1.ne') (·.1.ne)

lemma Forward.left (h : Forward c a b) (hx : x ∈ uIcc a b) : Forward c a x := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rw [uIcc_of_le h'] at hx
    exact .inl ⟨h,hx.1⟩
  · rw [uIcc_of_ge h'] at hx
    exact .inr ⟨h,hx.2⟩

lemma Forward.right (h : Forward c a b) (hx : x ∈ uIcc a b) : Forward c x b := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rw [uIcc_of_le h'] at hx
    exact .inl ⟨h,hx.2⟩
  · rw [uIcc_of_ge h'] at hx
    exact .inr ⟨h,hx.1⟩

lemma Forward.oriented (h : Forward c a b) (g : ℝ → ℝ) :
    (∫ x in a..b, g x / c) = (∫ x in uIcc a b, g x) / |c| := by
  rw [intervalIntegral.integral_div]
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rw [intervalIntegral.integral_of_le h', uIcc_of_le h', abs_of_pos h,
      integral_Icc_eq_integral_Ioc]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h',
      uIcc_of_ge h', abs_of_neg h, integral_Icc_eq_integral_Ioc, div_neg, neg_div]

lemma Moving.restrict (h : Moving a b c r p l) (hs : uIcc x y ⊆ uIcc a b) :
    Moving x y c r p l :=
  ⟨h.rate.mono_set hs,h.gain.mono_set hs,h.regular.mono hs,
    h.ode.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))⟩

lemma Moving.balance (h : Moving a b c r p l) (hf : Forward c a b) :
    |c| * l b + (∫ z in uIcc a b, r z * l z) = |c| * l a + ∫ z in uIcc a b, p z := by
  have h₁ := h.regular.integral_deriv_eq_sub
  have h₂ : (∫ z in a..b, deriv l z) = ∫ z in a..b, (p z - r z * l z) / c := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict h.ode] with z hz hmem
    exact (hz (uIoc_subset_uIcc hmem)).deriv
  rw [h₂, hf.oriented (fun z => p z - r z * l z)] at h₁
  have h₃ := (intervalIntegrable_iff').mp (h.rate.mul_continuousOn h.regular.continuousOn)
  rw [integral_sub ((intervalIntegrable_iff').mp h.gain) h₃,
    div_eq_iff (abs_ne_zero.mpr hf.ne)] at h₁
  linarith

lemma Moving.factor (h : Moving a b c r p l) :
    l b * Real.exp (∫ z in a..b, r z / c) =
      l a + ∫ y in a..b, (p y * Real.exp (∫ z in a..y, r z / c)) / c := by
  let R := fun x => ∫ z in a..x, r z / c
  have hr : IntervalIntegrable (fun z => r z / c) volume a b :=
    ⟨h.rate.1.div_const c,h.rate.2.div_const c⟩
  have hR : AbsolutelyContinuousOnInterval R a b :=
    hr.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hs := h.regular.fun_mul (ac_comp_smooth hR Real.contDiff_exp)
  have hi := hs.integral_deriv_eq_sub
  have he : (∫ y in a..b, deriv (fun z => l z * Real.exp (R z)) y) =
      ∫ y in a..b, p y * Real.exp (R y) / c := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict h.ode,hr.ae_hasDerivAt_integral] with y hy hd hmem
    have hy' := uIoc_subset_uIcc hmem
    have hRy : HasDerivAt R (r y / c) y := hd hy' a (by simp)
    refine ((hy hy').mul hRy.exp).deriv.trans ?_
    ring
  rw [he] at hi
  have ha : R a = 0 := by simp [R]
  rw [ha, Real.exp_zero, mul_one] at hi
  exact (sub_eq_iff_eq_add'.mp hi.symm)

lemma Moving.formula (h : Moving a b c r p l) (hf : Forward c a b) :
    l b = l a * Real.exp (-(pathMass r b a / |c|)) +
      ∫ y in uIcc a b, p y * (Real.exp (-(pathMass r b y / |c|)) / |c|) := by
  let R := fun x => ∫ z in a..x, r z / c
  have hr : IntervalIntegrable (fun z => r z / c) volume a b :=
    ⟨h.rate.1.div_const c,h.rate.2.div_const c⟩
  have hd (y) (hy : y ∈ uIcc a b) : -(pathMass r b y / |c|) = R y - R b := by
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hr.mono_set (uIcc_subset_uIcc_left hy)) (hr.mono_set (uIcc_subset_uIcc_right hy))
    rw [(hf.right hy).oriented r] at he
    rw [pathMass, uIcc_comm]
    unfold R
    linarith
  have H := h.factor
  rw [hf.oriented (fun y => p y * Real.exp (R y))] at H
  have h0 : R a = 0 := by simp [R]
  rw [hd a left_mem_uIcc, h0, zero_sub]
  calc
    _ = (l a + (∫ y in uIcc a b, p y * Real.exp (R y)) / |c|) * Real.exp (-R b) := by
      rw [← H, mul_assoc, ← Real.exp_add, show (∫ z in a..b, r z / c) + -R b = 0
        from add_neg_cancel _, Real.exp_zero, mul_one]
    _ = _ := by
      rw [add_mul, ← integral_div, ← integral_mul_const]
      congr 1
      apply setIntegral_congr_fun measurableSet_uIcc
      intro y hy
      dsimp only
      rw [hd y hy, sub_eq_add_neg, Real.exp_add]
      ring

end Slab

end Matter
end

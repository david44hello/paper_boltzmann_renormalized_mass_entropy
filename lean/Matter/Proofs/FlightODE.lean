-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem ac_comp_smooth {a b : ℝ} {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ContDiff ℝ 1 g) : AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  obtain ⟨C,hC⟩ := hf.exists_bound
  obtain ⟨K,hK⟩ := (hg.contDiffOn (s := Icc (-C) C)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun x hx => abs_le.mp (by simpa using hC x hx)) hf

/-- Signed scalar linear transport on an unoriented interval. -/
theorem flight_ode {a b c : ℝ} (hc : c ≠ 0)
    (r p : ℝ → ℝ) (hr : IntervalIntegrable r volume a b)
    (hp : IntervalIntegrable p volume a b) (u : ℝ) :
    ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l a b ∧ l a = u ∧
      ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt l ((p x - r x * l x)/c) x := by
  let R : ℝ → ℝ := fun x => ∫ t in a..x, r t / c
  have hr' : IntervalIntegrable (fun t => r t / c) volume a b :=
    ⟨hr.1.div_const c, hr.2.div_const c⟩
  have hp' : IntervalIntegrable (fun t => p t / c) volume a b :=
    ⟨hp.1.div_const c, hp.2.div_const c⟩
  have hR_ac : AbsolutelyContinuousOnInterval R a b :=
    hr'.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hq : IntervalIntegrable (fun t => Real.exp (R t) * (p t / c)) volume a b :=
    hp'.continuousOn_mul (Real.continuous_exp.comp_continuousOn hR_ac.continuousOn)
  let Q : ℝ → ℝ := fun x => ∫ t in a..x, Real.exp (R t) * (p t / c)
  have hQ_ac : AbsolutelyContinuousOnInterval Q a b :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have h_exp_ac : AbsolutelyContinuousOnInterval (fun x => Real.exp (-R x)) a b :=
    ac_comp_smooth hR_ac.neg Real.contDiff_exp
  have h_uQ_ac : AbsolutelyContinuousOnInterval (fun x => u + Q x) a b :=
    ac_comp_smooth hQ_ac (g := fun z => u + z) (by fun_prop)
  let l : ℝ → ℝ := fun x => Real.exp (-R x) * (u + Q x)
  refine ⟨l, h_exp_ac.fun_mul h_uQ_ac, by simp [l, R, Q], ?_⟩
  rw [ae_restrict_iff' measurableSet_uIcc]
  filter_upwards [hr'.ae_hasDerivAt_integral,hq.ae_hasDerivAt_integral] with x hrx hqx hx
  have hRx : HasDerivAt R (r x / c) x := hrx hx a (by simp)
  have hQx : HasDerivAt Q (Real.exp (R x) * (p x / c)) x := hqx hx a (by simp)
  have hexp : HasDerivAt (fun x => Real.exp (-R x)) (Real.exp (-R x) * -(r x / c)) x :=
    hRx.neg.exp
  have huQ : HasDerivAt (fun x => u + Q x) (Real.exp (R x) * (p x / c)) x :=
    hQx.const_add u
  convert hexp.mul huQ using 1
  have hcancel : Real.exp (-R x) * Real.exp (R x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only [l]
  linear_combination -(p x / c) * hcancel

end Matter
end

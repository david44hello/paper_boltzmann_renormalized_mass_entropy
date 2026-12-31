-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem low_rate_cost {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < ε) :
    ENNReal.ofReal |y - x| ≤
      ENNReal.ofReal (2 + 2 / ε) * diss x y + ENNReal.ofReal ε * ENNReal.ofReal x := by
  have he' : 0 < 2 + 2/ε := by positivity
  by_cases heq : x = y
  · subst y
    simp
  by_cases hz : x = 0 ∨ y = 0
  · simp [diss, heq, hz, ENNReal.mul_top (ENNReal.ofReal_pos.mpr he').ne']
  push Not at hz
  have hx' := hx.lt_of_ne (Ne.symm hz.1)
  have hy' := hy.lt_of_ne (Ne.symm hz.2)
  have aux (a b : ℝ) (ha : 0 < a) (hab : a < b) (hax : a ≤ x) :
      b-a ≤ (2+2/ε) * ((b-a)*Real.log (b/a)) + ε*x := by
    have hb := ha.trans hab
    have hd := sub_pos.mpr hab
    have log : (b-a)/b ≤ Real.log (b/a) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at h1
      rw [Real.log_div hb.ne' ha.ne', sub_div, div_self hb.ne']
      linarith
    by_cases h : b-a ≤ ε*x
    · have h0 : 0 ≤ Real.log (b/a) := (div_nonneg hd.le hb.le).trans log
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h1 : b ≤ (2+2/ε)*(b-a) := by
        have h2 : a ≤ (b-a)/ε :=
          hax.trans ((le_div_iff₀ he).mpr (by linarith))
        rw [add_mul, div_mul_eq_mul_div]
        linarith [show 2 * (b-a) / ε = 2 * ((b-a)/ε) by ring]
      have h3 : 1 ≤ (2+2/ε)*Real.log (b/a) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left log he'.le)
        rw [← mul_div_assoc, one_le_div hb]
        exact h1
      exact (by
        have h4 := mul_le_mul_of_nonneg_right h3 hd.le
        linarith [mul_nonneg he.le hx])
  have hle : |y - x| ≤ (2 + 2 / ε) * ((y-x) * Real.log (y/x)) + ε*x := by
    rcases lt_or_gt_of_ne heq with h|h
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact aux x y hx' h le_rfl
    rw [abs_of_neg (sub_neg.mpr h), neg_sub, show (y-x) * Real.log (y/x) =
      (x-y) * Real.log (x/y) by rw [Real.log_div hy'.ne' hx'.ne', Real.log_div hx'.ne' hy'.ne']; ring]
    exact aux y x hy' h h.le
  rw [diss, ite_eq_right heq, ite_eq_right (not_or.mpr hz)]
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [← ENNReal.ofReal_mul he'.le, ← ENNReal.ofReal_mul he.le]
  exact ENNReal.ofReal_add_le
end Matter
end

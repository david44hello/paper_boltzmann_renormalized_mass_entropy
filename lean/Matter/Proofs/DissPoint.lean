-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem diss_large {x y κ r : ℝ} (hx : κ*r ≤ x) (hk : 0 < κ)
    (hy : 0 ≤ y) (hr : 1 ≤ r)
    (hxy : 2*y ≤ x) (hgap : y * r ^ (1/4:ℝ) ≤ x) :
    ENNReal.ofReal ((κ/8)*r*Real.log r) ≤ diss x y := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos hk hr0) hx
  have hne : x ≠ y := by linarith only [hx0, hxy]
  rw [diss, if_neg hne]
  by_cases hy0 : y = 0
  · rw [if_pos (Or.inr hy0)]
    exact le_top
  rw [if_neg (show ¬ (x = 0 ∨ y = 0) from fun h => h.elim hx0.ne' hy0)]
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hratio : r ^ (1/4:ℝ) ≤ x / y := by
    apply (le_div_iff₀ hypos).2
    rw [mul_comm]
    exact hgap
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hr0 (1/4:ℝ)) hratio
  rw [Real.log_rpow hr0] at hlog
  have hdiff : κ*r/2 ≤ x - y := by linarith only [hx, hxy]
  apply ENNReal.ofReal_le_ofReal
  calc
    (κ/8)*r*Real.log r = (κ*r/2) * ((1/4:ℝ) * Real.log r) := by ring
    _ ≤ (x - y) * Real.log (x / y) :=
      mul_le_mul hdiff hlog
        (mul_nonneg (by norm_num) (Real.log_nonneg hr))
        (by linarith only [hx0, hxy])
    _ = (y - x) * Real.log (y / x) := by
      rw [Real.log_div hx0.ne' hy0, Real.log_div hy0 hx0.ne']
      ring

end Matter
end

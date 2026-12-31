-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Symmetrized
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem pairLog_bound (n : ℕ) (q : ℝ × ℝ) :
    |pairLog n q| ≤ 2 * (n : ℝ) := by
  let C := clip (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlo (x : ℝ) : Real.exp (-(n : ℝ)) ≤ C x :=
    le_max_left _ _
  have hhi (x : ℝ) : C x ≤ Real.exp (n : ℝ) :=
    max_le (Real.exp_le_exp.mpr ((neg_nonpos.mpr hn).trans hn))
      (min_le_left _ _)
  have hpos (x : ℝ) : 0 < C x :=
    (Real.exp_pos _).trans_le (hlo x)
  have hlog (x : ℝ) : |Real.log (C x)| ≤ (n : ℝ) := by
    apply abs_le.mpr
    constructor
    · simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos _) (hlo x)
    · simpa only [Real.log_exp] using
        Real.log_le_log (hpos x) (hhi x)
  change |Real.log (C q.1 * C q.2)| ≤ 2 * (n : ℝ)
  rw [Real.log_mul (hpos q.1).ne' (hpos q.2).ne', two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hlog q.1) (hlog q.2))

theorem cut_pair_size (n : ℕ) (p : Quad) (hp : admissiblePair p) :
    |symCut n p| ≤ (4 * (n:ℝ)) * (p.1.1*p.1.2 + p.2.1*p.2.2) := by
  rcases hp with ⟨ha, hb, hc, hd⟩
  have hx := mul_nonneg ha hb
  have hy := mul_nonneg hc hd
  have hsub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hprod : |p.1.1*p.1.2 - p.2.1*p.2.2| ≤
      p.1.1*p.1.2 + p.2.1*p.2.2 := by
    simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using
      hsub (p.1.1*p.1.2) (p.2.1*p.2.2)
  have hlogs : |pairLog n p.1 - pairLog n p.2| ≤ 4 * (n : ℝ) := by
    calc
      _ ≤ |pairLog n p.1| + |pairLog n p.2| := hsub _ _
      _ ≤ 2 * (n : ℝ) + 2 * (n : ℝ) :=
        add_le_add (pairLog_bound n p.1) (pairLog_bound n p.2)
      _ = 4 * (n : ℝ) := by ring
  rw [symCut, abs_mul, mul_comm (4 * (n : ℝ))]
  exact mul_le_mul hprod hlogs (abs_nonneg _) (add_nonneg hx hy)

theorem symCut_measurable (n : ℕ) : Measurable (symCut n) := by
  let C := clip (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))
  have hm : Continuous (fun q : ℝ × ℝ => C q.1 * C q.2) := by
    unfold C clip
    fun_prop
  have hpair : Measurable (pairLog n) :=
    Real.measurable_log.comp hm.measurable
  have hdiff : Measurable (fun p : Quad =>
      p.1.1 * p.1.2 - p.2.1 * p.2.2) := by
    fun_prop
  exact hdiff.mul ((hpair.comp measurable_fst).sub (hpair.comp measurable_snd))

theorem crossTerm_measurable : Measurable crossTerm := by
  apply Continuous.measurable
  unfold crossTerm
  fun_prop

theorem symD_measurable : Measurable symD := by
  have hx : Continuous (fun p : Quad => p.1.1 * p.1.2) := by
    fun_prop
  have hy : Continuous (fun p : Quad => p.2.1 * p.2.2) := by
    fun_prop
  have hzero : Continuous (fun _ : Quad => (0 : ℝ)) := continuous_const
  have heq := (isClosed_eq hx hy).measurableSet
  have hz : MeasurableSet {p : Quad |
      p.1.1 * p.1.2 = 0 ∨ p.2.1 * p.2.2 = 0} :=
    (isClosed_eq hx hzero).measurableSet.union
      (isClosed_eq hy hzero).measurableSet
  have hlog := Real.measurable_log.comp (hy.measurable.div hx.measurable)
  unfold symD diss
  refine Measurable.ite heq measurable_const ?_
  refine Measurable.ite hz measurable_const ?_
  exact ENNReal.continuous_ofReal.measurable.comp
    ((hy.measurable.sub hx.measurable).mul hlog)

end Matter
end

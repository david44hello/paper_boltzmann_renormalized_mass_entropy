-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem cut_log_bound (n : ℕ) (x : ℝ) : |cutLog n x| ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he : Real.exp (-(n : ℝ)) ≤ Real.exp (n : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hl : Real.exp (-(n : ℝ)) ≤
      clip (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) x := by
    exact le_max_left _ _
  have hu : clip (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) x ≤
      Real.exp (n : ℝ) := by
    exact max_le he (min_le_left _ _)
  unfold cutLog
  apply abs_le.mpr
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hl
  · simpa only [Real.log_exp] using
      Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hl) hu

theorem mom_integrable {ν : Measure Quad} (n : ℕ)
    (hp : ∀ᵐ p ∂ν, admissiblePair p)
    (hi : Integrable incoming ν) (ho : Integrable outgoing ν) :
    Integrable (momCut n) ν := by
  have hc : Continuous (fun p : Quad =>
      clip (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) p.1.1) := by
    unfold clip
    fun_prop
  have hlog : Measurable (fun p : Quad => cutLog n p.1.1) :=
    Real.measurable_log.comp hc.measurable
  refine ((hi.add ho).mul_const (n : ℝ)).mono' ?_ ?_
  · exact (hi.sub ho).aestronglyMeasurable.mul hlog.aestronglyMeasurable
  · filter_upwards [hp] with p h
    have ha : 0 ≤ incoming p := mul_nonneg h.1 h.2.1
    have hb : 0 ≤ outgoing p := mul_nonneg h.2.2.1 h.2.2.2
    have hd : |incoming p - outgoing p| ≤ incoming p + outgoing p :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    change ‖(incoming p - outgoing p) * cutLog n p.1.1‖ ≤
      (incoming p + outgoing p) * (n : ℝ)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hd (cut_log_bound n p.1.1) (abs_nonneg _) (add_nonneg ha hb)

theorem pair_symmetric_size {ν : Measure Quad} (hs : PairSymmetry ν)
    (hi : Integrable incoming ν) : Integrable outgoing ν := by
  have hm : Measurable flipTime := by
    unfold flipTime
    fun_prop
  have hi' : Integrable incoming (Measure.map flipTime ν) := by
    rw [hs.1]
    exact hi
  change Integrable (incoming ∘ flipTime) ν
  exact (integrable_map_measure hi'.aestronglyMeasurable hm.aemeasurable).mp hi'

end Matter
end

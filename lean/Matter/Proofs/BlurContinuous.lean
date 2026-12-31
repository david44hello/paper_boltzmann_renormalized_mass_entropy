-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma weight_pos (r : ℝ) (x : V) : 0 < weight r x :=
  Real.exp_pos _

private lemma weight_le_one (r : ℝ) (x : V) : weight r x ≤ 1 := by
  unfold weight
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma weight_continuous (r : ℝ) : Continuous (weight r) := by
  unfold weight
  have h1 : Continuous (fun x : V => r⁻¹ • x) := continuous_const_smul r⁻¹
  exact Real.continuous_exp.comp ((h1.norm.pow 2).neg)

private lemma norm_mul_weight_le (g : Gas) (r : ℝ) (x y : V) :
    ‖g y * weight r (x - y)‖ ≤ ‖g y‖ := by
  calc ‖g y * weight r (x - y)‖
      = ‖g y‖ * ‖weight r (x - y)‖ := norm_mul _ _
    _ = ‖g y‖ * weight r (x - y) := by rw [Real.norm_of_nonneg (weight_pos r (x - y)).le]
    _ ≤ ‖g y‖ * 1 := mul_le_mul_of_nonneg_left (weight_le_one r (x - y)) (norm_nonneg _)
    _ = ‖g y‖ := mul_one _

theorem blur_integrable {g : Gas} (hi : Integrable g) (r : ℝ) (x : V) :
    Integrable (fun y => g y * weight r (x-y)) := by
  have hcont : Continuous (fun y : V => weight r (x - y)) :=
    (weight_continuous r).comp (Continuous.sub continuous_const continuous_id)
  exact hi.mono (hi.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun y => norm_mul_weight_le g r x y)

theorem blur_regular {g : Gas} (hi : Integrable g) (hn : ∀ᵐ x, 0 ≤ g x)
    (hz : ¬ ∀ᵐ x, g x = 0) (r : ℝ) :
    Continuous (blur r g) ∧ ∀ x, 0 < blur r g x := by
  refine ⟨?_, ?_⟩
  · change Continuous fun x => ∫ y, g y * weight r (x - y)
    exact continuous_of_dominated (bound := fun y => ‖g y‖)
      (fun x => (blur_integrable hi r x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => norm_mul_weight_le g r x y)
      hi.norm
      (Eventually.of_forall fun y => Continuous.mul continuous_const
        ((weight_continuous r).comp (Continuous.sub continuous_id continuous_const)))
  · intro x
    unfold blur
    have hnn : 0 ≤ᵐ[volume] fun y => g y * weight r (x - y) :=
      hn.mono fun y hy => mul_nonneg hy (weight_pos r (x - y)).le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm fun h0 => hz ?_)
    have hzero : ∀ᵐ y, g y * weight r (x - y) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn (blur_integrable hi r x)).mp h0
    exact hzero.mono fun y hy =>
      (mul_eq_zero.mp hy).resolve_right (weight_pos r (x - y)).ne'

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem gaussian_mass_pos (b : ℝ) (hb : 0 < b) :
    0 < ∫ v : V, Real.exp (-b * ‖v‖ ^ 2) := by
  first
  | rw [GaussianFourier.integral_rexp_neg_mul_sq_norm] <;> positivity
  | simp only [neg_mul]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm] <;> positivity

private theorem gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun v : V => Real.exp (-b * ‖v‖ ^ 2)) := by
  by_contra h
  exact (gaussian_mass_pos b hb).ne' (integral_undef h)

private theorem gaussian_energy_bound (x : ℝ) :
    x * Real.exp (-x) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
  have h : x ≤ 2 * Real.exp (x / 2) := by
    linarith [Real.add_one_le_exp (x / 2)]
  calc
    x * Real.exp (-x) ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [mul_assoc, ← Real.exp_add,
        show x / 2 + -x = -(1 / 2 : ℝ) * x by ring]

private theorem gaussian_energy_integrable :
    Integrable (fun v : V => ‖v‖ ^ 2 * Real.exp (-(‖v‖ ^ 2))) := by
  refine ((gaussian_integrable (1 / 2) (by norm_num)).const_mul (2 : ℝ)).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg ‖v‖) (Real.exp_pos _).le)]
    exact gaussian_energy_bound (‖v‖ ^ 2)

theorem gaussian_initial : Initial (Maxwell 1 1 0) ∧ finiteEntropy (Maxwell 1 1 0) := by
  have heq : Maxwell 1 1 0 = (fun v : V => Real.exp (-(‖v‖ ^ 2))) := by
    funext v
    simp [Maxwell]
  rw [heq]
  refine ⟨⟨?_, ?_, ?_, ?_, gaussian_energy_integrable⟩, ?_⟩
  · exact Eventually.of_forall fun v => (Real.exp_pos _).le
  · exact ⟨fun r => Real.exp (-(r ^ 2)), Eventually.of_forall fun _ => rfl⟩
  · simpa only [neg_mul, one_mul] using gaussian_integrable 1 (by norm_num)
  · unfold mass
    simpa only [neg_mul, one_mul] using gaussian_mass_pos 1 (by norm_num)
  · unfold finiteEntropy
    refine gaussian_energy_integrable.neg.congr (Eventually.of_forall fun v => ?_)
    change -(‖v‖ ^ 2 * Real.exp (-(‖v‖ ^ 2))) =
      Real.exp (-(‖v‖ ^ 2)) * Real.log (Real.exp (-(‖v‖ ^ 2)))
    rw [Real.log_exp, mul_neg, mul_comm]

end Matter
end

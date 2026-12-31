-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma norm_pair_sq (x y : V) :
    ‖x + y‖^2 + ‖x - y‖^2 = 2 * (‖x‖^2 + ‖y‖^2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem conservation_energy (v w : V) (σ : Direction) :
    ‖left v w σ‖^2 + ‖right v w σ‖^2 = ‖v‖^2 + ‖w‖^2 := by
  have hσ : ‖σ.val‖ = 1 := by
    have hs : dist σ.val (0 : V) = 1 := σ.property
    simpa only [dist_zero_right] using hs
  have hd : ‖‖v - w‖ • σ.val‖ = ‖v - w‖ := by
    rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have hh : ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ :=
    Real.norm_of_nonneg (by norm_num)
  unfold left right
  rw [norm_smul, norm_smul, hh, mul_pow, mul_pow, ← mul_add,
    norm_pair_sq, hd, norm_pair_sq]
  ring

theorem maxwell_product (a c : ℝ) (v w : V) (σ : Direction) :
    Maxwell a c 0 (left v w σ) * Maxwell a c 0 (right v w σ) =
      Maxwell a c 0 v * Maxwell a c 0 w := by
  have h (x y : V) :
      Maxwell a c 0 x * Maxwell a c 0 y =
        a^2 * Real.exp (-c * (‖x‖^2 + ‖y‖^2)) := by
    simp only [Maxwell, sub_zero, mul_add, Real.exp_add]
    ring
  rw [h, h, conservation_energy]

theorem maxwell_equilibrium (a c : ℝ) (B : Kernel) :
    (∀ v, collision B (Maxwell a c 0) true v = collision B (Maxwell a c 0) false v) ∧
    (∀ v, Q B (Maxwell a c 0) v = 0) ∧ dissipation B (Maxwell a c 0) = 0 := by
  have rates : ∀ v, collision B (Maxwell a c 0) true v =
      collision B (Maxwell a c 0) false v := by
    intro v
    simp [collision, maxwell_product]
  refine ⟨rates, ?_, ?_⟩
  · intro v
    rw [Q, rates v, sub_self]
  · simp [dissipation, maxwell_product, diss]

end Matter
end

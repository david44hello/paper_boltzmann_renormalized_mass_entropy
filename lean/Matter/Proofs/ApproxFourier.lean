-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxProbe

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

private theorem trig_quad (x y : ℝ) (f : ℝ → ℝ) (hb : |f x| ≤ 1)
    (he : f (x+y) + f (x-y) = 2*f x*Real.cos y) :
    |f (x+y) + f (x-y) - 2 * f x| ≤ y^2 := by
  have ht : 2*|Real.cos y - 1| ≤ y^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    have hs := Real.cos_two_mul' (y/2)
    rw [show 2*(y/2) = y by ring] at hs
    linarith [Real.sin_sq_add_cos_sq (y/2),Real.sin_sq_le_sq (x := y/2)]
  rw [he,← mul_sub_one,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by norm_num : (0:ℝ) ≤ 2) hb) (abs_nonneg _)) ht

theorem trig_probe (L : StrongDual ℝ V) (f : ℝ → ℝ)
    (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (he : ∀ x y, f (x+y) + f (x-y) = 2*f x*Real.cos y) :
    Probe (fun v => f (L v)) (‖L‖^2) := by
  refine ⟨hc.comp L.continuous,⟨1,fun v => hb _⟩,sq_nonneg _,?_⟩
  have h (x y : V) :
      |f (L (x+y)) + f (L (x-y)) - 2*f (L x)| ≤ ‖L‖^2 * ‖y‖^2 := by
    rw [map_add,map_sub,← mul_pow]
    apply (trig_quad _ _ _ (hb _) (he _ _)).trans
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (L.le_opNorm y) 2
  exact fun x => absolute_midpoint (χ := fun v => f (L v)) (sq_nonneg _) h _ _ _

theorem cos_probe (L : StrongDual ℝ V) : Probe (fun v => Real.cos (L v)) (‖L‖^2) :=
  trig_probe L Real.cos Real.continuous_cos Real.abs_cos_le_one fun x y => by
    rw [Real.cos_add,Real.cos_sub]; ring

theorem sin_probe (L : StrongDual ℝ V) : Probe (fun v => Real.sin (L v)) (‖L‖^2) :=
  trig_probe L Real.sin Real.continuous_sin Real.abs_sin_le_one fun x y => by
    rw [Real.sin_add,Real.sin_sub]; ring

end Approx

end Matter
end

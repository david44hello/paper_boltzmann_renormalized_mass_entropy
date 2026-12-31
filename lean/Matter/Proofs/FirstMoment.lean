-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem first_moment_bound (g : Gas) (hi : Integrable g) (he : kinetic g)
    (hn : ∀ᵐ v, 0 ≤ g v) :
    Integrable (fun v => ‖v‖ * g v) ∧
    2 * mass g * (∫ v, ‖v‖ * g v) ≤ (mass g)^3 + energy g := by
  unfold kinetic at he
  have hj : Integrable (fun v => ‖v‖ * g v) := by
    have hm : AEStronglyMeasurable (fun v : V => ‖v‖) volume :=
      continuous_norm.aestronglyMeasurable
    refine (hi.add he).mono' (hm.mul hi.aestronglyMeasurable) ?_
    filter_upwards [hn] with v hv
    change ‖(‖v‖ * g v : ℝ)‖ ≤ g v + ‖v‖ ^ 2 * g v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg v) hv)]
    have h : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg ‖v‖]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h hv
  refine ⟨hj, ?_⟩
  calc
    2 * mass g * (∫ v, ‖v‖ * g v) =
        ∫ v, (2 * mass g) * (‖v‖ * g v) := by
      rw [integral_const_mul]
    _ ≤ ∫ v, ((mass g)^2 * g v + ‖v‖ ^ 2 * g v) := by
      refine integral_mono_ae (hj.const_mul (2 * mass g))
        ((hi.const_mul ((mass g)^2)).add he) ?_
      filter_upwards [hn] with v hv
      change (2 * mass g) * (‖v‖ * g v) ≤
        (mass g)^2 * g v + ‖v‖ ^ 2 * g v
      have h : 2 * mass g * ‖v‖ ≤ (mass g)^2 + ‖v‖ ^ 2 := by
        nlinarith [sq_nonneg (mass g - ‖v‖)]
      simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right h hv
    _ = (mass g)^3 + energy g := by
      rw [integral_add (hi.const_mul ((mass g)^2)) he, integral_const_mul]
      unfold mass energy
      ring

theorem loss_majorant_slice (g : Gas) (hi : Integrable g) (he : kinetic g)
    (hn : ∀ᵐ v, 0 ≤ g v) :
    (∫⁻ v, ENNReal.ofReal (g v * ((1 + ‖v‖) * mass g + ∫ w, ‖w‖ * g w))) ≤
      ENNReal.ofReal (mass g + 2 * (mass g)^3 + energy g) := by
  obtain ⟨hj, hbound⟩ := first_moment_bound g hi he hn
  let J : ℝ := ∫ w, ‖w‖ * g w
  have hm : 0 ≤ mass g := integral_nonneg_of_ae hn
  have hJ : 0 ≤ J := by
    dsimp only [J]
    apply integral_nonneg_of_ae
    filter_upwards [hn] with w hw
    exact mul_nonneg (norm_nonneg w) hw
  let F : Gas := fun v => g v * ((1 + ‖v‖) * mass g + J)
  have hF : F = (fun v => (mass g + J) * g v + mass g * (‖v‖ * g v)) := by
    funext v
    dsimp only [F]
    ring
  have hFi : Integrable F := by
    rw [hF]
    exact (hi.const_mul (mass g + J)).add (hj.const_mul (mass g))
  have hFn : ∀ᵐ v, 0 ≤ F v := by
    filter_upwards [hn] with v hv
    exact mul_nonneg hv
      (add_nonneg (mul_nonneg (add_nonneg zero_le_one (norm_nonneg v)) hm) hJ)
  have hm2 : (mass g)^2 ≤ mass g + (mass g)^3 := by
    nlinarith [mul_nonneg hm (sq_nonneg (mass g - 1)), sq_nonneg (mass g)]
  change 2 * mass g * J ≤ (mass g)^3 + energy g at hbound
  change (∫⁻ v, ENNReal.ofReal (F v)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hFi hFn]
  apply ENNReal.ofReal_le_ofReal
  rw [hF, integral_add (hi.const_mul (mass g + J)) (hj.const_mul (mass g)),
    integral_const_mul, integral_const_mul]
  change (mass g + J) * mass g + mass g * J ≤
    mass g + 2 * (mass g)^3 + energy g
  calc
    (mass g + J) * mass g + mass g * J =
        (mass g)^2 + 2 * mass g * J := by ring
    _ ≤ (mass g + (mass g)^3) + ((mass g)^3 + energy g) :=
      add_le_add hm2 hbound
    _ = mass g + 2 * (mass g)^3 + energy g := by ring

end Matter
end

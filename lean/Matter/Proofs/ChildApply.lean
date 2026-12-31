-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ChildMean
public import Matter.Proofs.Tagged

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {f u : Cloud}

lemma speed_meas : Measurable speed := measurable_id.norm.ennreal_ofReal

lemma flight_meas {N : V → ℝ} (hn : Measurable N) :
    Measurable (fun v => ENNReal.ofReal (flightTime N v)) := by
  unfold flightTime
  fun_prop

theorem after_collision {m : ℝ} (hm : m ∈ Icc 0 1) {N : V → ℝ}
    (hN : Measurable N) (hn : ∀ v w, m * ‖v-w‖ ≤ N v + N w) (v w : V) :
    speed (v-w) * (∫⁻ σ, ENNReal.ofReal (flightTime N (left v w σ)) ∂angular) ≤
      kernel m := by
  unfold kernel
  split_ifs with h
  · exact le_top
  exact child_mean (hm.1.lt_of_ne (Ne.symm h)) hm.2 _ hN hn v w

theorem tagged_dens (hf : Measurable f) (hu : Measurable u)
    {m : ℝ} (hm : m ∈ Icc 0 1) {N : V → ℝ}
    (hN : Measurable N) (hn : ∀ v w, m * ‖v-w‖ ≤ N v + N w) :
    (∫⁻ v, tagged f u v * ENNReal.ofReal (flightTime N v)) ≤
      (dens u * dens f) * kernel m := by
  rw [tagged_test f u _ hf hu (flight_meas hN), dens, dens,
    ← lintegral_mul_const _ hu, ← lintegral_mul_const _ (hu.mul_const _)]
  refine lintegral_mono fun v => ?_
  dsimp only
  rw [← lintegral_const_mul _ hf, ← lintegral_mul_const _ (hf.const_mul _)]
  exact lintegral_mono fun w => mul_le_mul_of_nonneg_left (after_collision hm hN hn v w) zero_le

theorem tagged_moment (hf : Measurable f) (hu : Measurable u)
    {m : ℝ} (hm : m ∈ Icc 0 1) {N : V → ℝ}
    (hN : Measurable N) (hn : ∀ v w, m * ‖v-w‖ ≤ N v + N w) :
    (∫⁻ v, tagged f u v * (speed v * ENNReal.ofReal (flightTime N v))) ≤
      (moment u * dens f + dens u * moment f) * kernel m := by
  have hφ : Measurable (fun v => speed v * ENNReal.ofReal (flightTime N v)) :=
    speed_meas.mul (flight_meas hN)
  have hsu : Measurable (fun v => speed v * u v) := speed_meas.mul hu
  have hsf : Measurable (fun v => speed v * f v) := speed_meas.mul hf
  rw [tagged_test f u _ hf hu hφ, dens, dens, moment, moment,
    ← lintegral_mul_const _ hsu, ← lintegral_mul_const _ hu,
    ← lintegral_add_left (hsu.mul_const _)]
  have hp : Measurable (fun v => speed v * u v * dens f + u v * moment f) := (hsu.mul_const (dens f)).add (hu.mul_const (moment f))
  unfold dens moment at hp
  rw [← lintegral_mul_const _ hp]
  refine lintegral_mono fun v => ?_
  dsimp only
  rw [← lintegral_const_mul _ hf, ← lintegral_const_mul _ hsf,
    ← lintegral_add_left (hf.const_mul _)]
  have hw : Measurable (fun w => speed v * u v * f w + u v * (speed w * f w)) := (hf.const_mul (speed v * u v)).add (hsf.const_mul (u v))
  rw [← lintegral_mul_const _ hw]
  refine lintegral_mono fun w => ?_
  let B := fun σ => ENNReal.ofReal (flightTime N (left v w σ))
  have hb : Measurable B := (flight_meas hN).comp
    (show Measurable (left v w) by unfold left; fun_prop)
  calc
    _ ≤ (u v * f w) * (speed (v-w) * ∫⁻ σ, (speed v + speed w) * B σ ∂angular) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lintegral_mono
        (fun σ => mul_le_mul_of_nonneg_right (speed_child v w σ) zero_le)) zero_le) zero_le
    _ = (u v * f w) * (speed v + speed w) * (speed (v-w) * ∫⁻ σ, B σ ∂angular) := by
      rw [lintegral_const_mul _ hb]; ac_rfl
    _ ≤ (u v * f w) * (speed v + speed w) * kernel m :=
      mul_le_mul_of_nonneg_left (after_collision hm hN hn v w) zero_le
    _ = _ := by ring

end Slab

end Matter
end

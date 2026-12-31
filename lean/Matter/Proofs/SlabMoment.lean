-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Slab

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

theorem speed_le (v w : V) : speed (v-w) ≤ speed v + speed w := by
  rw [speed, speed, speed, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le v w)

theorem rate_le (f : Cloud) (hf : Measurable f) (v : V) :
    rate f v ≤ speed v * dens f + moment f := by
  have hm : Measurable (fun w => speed v * f w) := hf.const_mul _
  rw [rate, dens, moment, ← lintegral_const_mul _ hf, ← lintegral_add_left hm]
  refine lintegral_mono fun w => ?_
  dsimp only
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (speed_le _ _) zero_le

theorem rate_triangle (f : Cloud) (hf : Measurable f) (u z : V) :
    dens f * speed (u-z) ≤ rate f u + rate f z := by
  have h : Measurable (fun w => speed (u-w) * f w) :=
    (measurable_const.sub measurable_id).norm.ennreal_ofReal.mul hf
  rw [dens, rate, rate, ← lintegral_mul_const _ hf, ← lintegral_add_left h]
  refine lintegral_mono fun w => ?_
  dsimp only
  rw [mul_comm, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hb := speed_le (u-w) (z-w)
  rwa [sub_sub_sub_cancel_right] at hb

theorem loss_le (f u : Cloud) (hf : Measurable f) (hu : Measurable u) :
    (∫⁻ v, rate f v * u v) ≤ moment u * dens f + dens u * moment f := by
  have h : Measurable (fun w => speed w * u w) := measurable_id.norm.ennreal_ofReal.mul hu
  rw [moment, dens, dens, moment, ← lintegral_mul_const _ h,
    ← lintegral_mul_const _ hu, ← lintegral_add_left (h.mul_const _)]
  refine lintegral_mono fun v => ?_
  refine (mul_le_mul_of_nonneg_right (rate_le f hf v) zero_le).trans_eq ?_
  unfold dens moment
  ring

end Slab

end Matter
end

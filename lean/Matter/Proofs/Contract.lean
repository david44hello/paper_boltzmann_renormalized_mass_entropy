-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.StepEstimate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b x : ℝ} {f u : Profile}

def loadCost (f u : Profile) (y : ℝ) :=
  moment (u y) * dens (f y) + dens (u y) * moment (f y)

lemma load_meas (hf : Borel f) (hu : Borel u) : Measurable (loadCost f u) :=
  ((moment_meas hu).mul (density_meas hf)).add ((density_meas hu).mul (moment_meas hf))

lemma load_bound (hf : Borel f) (hu : Borel u)
    {A : ℝ≥0∞} (ha : ∀ y ∈ Icc a b, dens (u y) ≤ A) :
    (∫⁻ y in Icc a b, loadCost f u y) ≤
      weighted a b f u + A * (∫⁻ y in Icc a b, moment (f y)) := by
  have hm : Measurable (fun y => moment (u y) * dens (f y)) :=
    (moment_meas hu).mul (density_meas hf)
  unfold loadCost weighted
  rw [lintegral_add_left hm, ← lintegral_const_mul _ (moment_meas hf)]
  refine add_le_add le_rfl (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact mul_le_mul_of_nonneg_right (ha y hy) zero_le

lemma Thin.pair_bound (h : Thin a b f) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ x in Icc a b, (∫⁻ y in Icc a b, q y * interaction f x y) * dens (f x)) ≤
      (∫⁻ y in Icc a b, q y) * ENNReal.ofReal (1/4) := by
  have hm : Measurable (fun p : ℝ × ℝ => q p.2 * (dens (f p.1) * interaction f p.2 p.1)) :=
    (hq.comp measurable_snd).mul (((density_meas h.meas).comp measurable_fst).mul
      (h.meas.interact.comp measurable_swap))
  calc
    _ = ∫⁻ x in Icc a b, ∫⁻ y in Icc a b, q y * (dens (f x) * interaction f y x) := by
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      have hi : Measurable (fun y => q y * interaction f x y) :=
        hq.mul (h.meas.interact.comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop))
      dsimp only
      rw [← lintegral_mul_const _ hi]
      apply lintegral_congr_ae
      filter_upwards with y
      rw [interaction_symm f x y]
      ac_rfl
    _ = ∫⁻ y in Icc a b, ∫⁻ x in Icc a b, q y * (dens (f x) * interaction f y x) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_mul_const _ hq]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hi : Measurable (fun x => dens (f x) * interaction f y x) :=
        (density_meas h.meas).mul
          (h.meas.interact.comp (show Measurable (fun x : ℝ => (y,x)) by fun_prop))
      rw [lintegral_const_mul _ hi]
      exact mul_le_mul_of_nonneg_left (h.small y hy) zero_le

lemma Thin.dens_contract (h : Thin a b f) (hu : Borel u)
    {A : ℝ≥0∞} (ha : ∀ y ∈ Icc a b, dens (u y) ≤ A) (hx : x ∈ Icc a b) :
    dens (advance a b (frequency f) f u x) ≤
      dens (f a) + dens (f b) + A * ENNReal.ofReal (1/4) := by
  refine (h.step_density hu hx).trans (add_le_add le_rfl ?_)
  have hi : Measurable (fun y => dens (f y) * interaction f x y) :=
    (density_meas h.meas).mul
      (h.meas.interact.comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.small x hx) (zero_le : 0 ≤ A))
  rw [← lintegral_const_mul _ hi]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha y hy) zero_le

lemma Thin.moment_contract (h : Thin a b f) (hu : Borel u)
    {A : ℝ≥0∞} (ha : ∀ y ∈ Icc a b, dens (u y) ≤ A) :
    weighted a b f (advance a b (frequency f) f u) ≤
      (moment (f a) + moment (f b)) * (∫⁻ x in Icc a b, dens (f x)) +
      (weighted a b f u + A * (∫⁻ x in Icc a b, moment (f x))) * ENNReal.ofReal (1/4) := by
  have hi := (density_meas h.meas).const_mul (moment (f a) + moment (f b))
  refine le_trans ?_ (add_le_add le_rfl ((h.pair_bound (load_meas h.meas hu)).trans
    (mul_le_mul_of_nonneg_right (load_bound h.meas hu ha) zero_le)))
  rw [← lintegral_const_mul _ (density_meas h.meas), ← lintegral_add_left hi]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h.step_moment hu hx) zero_le

end Slab

end Matter
end

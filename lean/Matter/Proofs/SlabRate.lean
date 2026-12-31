-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ProfileLift
public import Matter.Proofs.RestrictAll
public import Matter.Proofs.LevelFull

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {F : Trajectory} {h : Field}

lemma hard_eq (v w : V) (σ : Direction) : hard v w σ = ‖v-w‖ := by simp [hard,grad]

lemma Represents.gain (rep : Represents F h) (x : ℝ) {g : Gas}
    (hg : ∀ᵐ v, g v = h (x,v)) :
    ∀ᵐ v, collision hard g true v = tagged (toProfile h x) (toProfile h x) v := by
  filter_upwards [post_eventual _ hg] with v hv
  apply lintegral_congr_ae
  filter_upwards [hv] with w hw
  apply lintegral_congr_ae
  filter_upwards [hw] with σ hs
  simp only [hard_eq, ↓reduceIte,hs.2.2.1,hs.2.2.2, speed,toProfile,
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (rep.nn _)]

lemma Represents.loss (rep : Represents F h) (x : ℝ) {g : Gas}
    (hg : ∀ᵐ v, g v = h (x,v)) :
    ∀ᵐ v, collision hard g false v = rate (toProfile h x) v * toProfile h x v := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  filter_upwards [hg] with v hv
  have hm : Measurable (fun w => speed (v-w) * toProfile h x w) :=
    (measurable_const.sub measurable_id).norm.ennreal_ofReal.mul (rep.borel.at_x x)
  rw [rate, ← lintegral_mul_const _ hm]
  apply lintegral_congr_ae
  filter_upwards [hg] with w hw
  simp only [hard_eq, Bool.false_eq_true, ↓reduceIte, hv,hw,speed,toProfile,
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (rep.nn _),
    lintegral_const, measure_univ,mul_one]
  ac_rfl

lemma Represents.loss_integral (rep : Represents F h) (t : ℝ) :
    ∀ᵐ x : V, fullCount (slice (F t) x) =
      ∫⁻ v, rate (toProfile h (x 0)) v * toProfile h (x 0) v := by
  filter_upwards [Measure.ae_ae_of_ae_prod (rep.equal t)] with x hx
  exact lintegral_congr_ae (rep.loss (x 0) hx)

lemma Represents.count_eq (rep : Represents F h) (sol : Solution circle hard univ F) :
    number circle hard F 0 1 = lossSum 0 1 (toProfile h) (toProfile h) := by
  let f := toProfile h
  let d := fun x => ∫⁻ v, rate (f x) v * f x v
  have hd : Measurable d := by
    have hi : Measurable (fun p : ℝ × V => rate (f p.1) p.2 * f p.1 p.2) :=
      Measurable.mul (rate_meas rep.borel) rep.borel
    exact hi.lintegral_prod_right'
  rw [full_count_number (restrict_univ sol 1)]
  have he (t : ℝ) : (∫⁻ x, fullCount (slice (F t) x) ∂space circle) =
      lossSum 0 1 f f := by
    refine (lintegral_congr_ae (μ := space circle) (ae_restrict_of_ae (rep.loss_integral t))).trans ?_
    refine (axis_cube.lintegral_comp hd).trans ?_
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc]
    rfl
  simp_rw [he]
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]

end Slab

end Matter
end

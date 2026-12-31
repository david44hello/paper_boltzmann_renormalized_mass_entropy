-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Slab
public import Matter.Proofs.MaxwellBal
public import Matter.Proofs.PositivePost

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

theorem tagged_test (f u φ : Cloud) (hf : Measurable f) (hu : Measurable u)
    (hφ : Measurable φ) :
    (∫⁻ v, tagged f u v * φ v) =
      ∫⁻ v, ∫⁻ w, (u v * f w) * (speed (v-w) * ∫⁻ σ, φ (left v w σ) ∂angular) := by
  unfold Cloud at f u
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  unfold Cloud at φ
  let H : V → V → V → V → ℝ≥0∞ := fun (v w z t : V) => u z * f t * φ v
  have hm : Measurable (fun p : (V × V) × (V × V) => H p.1.1 p.1.2 p.2.1 p.2.2) := by
    unfold H
    fun_prop
  have he := Exchange.collision_exchange_lintegral H hm
  simp only [H, Exchange.vPost_eq, Exchange.wPost_eq, show Exchange.sphereProb = angular from rfl] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
    have hm' : Measurable (fun p : V × Direction =>
        speed (v-p.1) * (u (left v p.1 p.2) * f (right v p.1 p.2))) := by
      unfold speed left right
      fun_prop
    dsimp only
    rw [tagged, ← lintegral_mul_const _ hm'.lintegral_prod_right]
    refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have hk : Measurable (fun σ => speed (v-w) * (u (left v w σ) * f (right v w σ))) :=
      by unfold left right; fun_prop
    rw [← lintegral_mul_const _ hk]
    exact lintegral_congr_ae (Eventually.of_forall fun σ => mul_assoc _ _ _)
  · refine lintegral_congr_ae (Eventually.of_forall fun v =>
      lintegral_congr_ae (Eventually.of_forall fun w => ?_))
    have hs : Measurable (fun σ => φ (left v w σ)) := by unfold left; fun_prop
    dsimp only
    have hk : Measurable (fun σ => u v * f w * φ (left v w σ)) := measurable_const.mul hs
    rw [lintegral_const_mul _ hk, lintegral_const_mul _ hs]
    exact mul_left_comm _ _ _

theorem tagged_total (f u : Cloud) (hf : Measurable f) (hu : Measurable u) :
    (∫⁻ v, tagged f u v) = ∫⁻ v, rate f v * u v := by
  unfold Cloud at f u
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have h := tagged_test f u (fun _ => 1) hf hu measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h
  rw [h]
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  have hm : Measurable (fun w => speed (v-w) * f w) := by unfold speed; fun_prop
  dsimp only
  rw [rate, ← lintegral_mul_const _ hm]
  refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
  ac_rfl

theorem speed_child (v w : V) (σ : Direction) :
    speed (left v w σ) ≤ speed v + speed w := by
  unfold speed
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [conservation_energy v w σ, sq_nonneg ‖right v w σ‖, norm_nonneg v,
    norm_nonneg w, mul_nonneg (norm_nonneg v) (norm_nonneg w), norm_nonneg (left v w σ)]

theorem tagged_mono {f u g : Cloud} (h : ∀ᵐ v, u v ≤ g v) :
    ∀ᵐ v, tagged f u v ≤ tagged f g v := by
  filter_upwards [post_eventual _ h] with v hv
  refine lintegral_mono_ae ?_
  filter_upwards [hv] with w hw
  refine lintegral_mono_ae ?_
  filter_upwards [hw] with σ hσ
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ.2.2.1 zero_le) zero_le

end Slab

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere
public import Matter.Proofs.AngularAverage

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem angular_mass (b : ℝ → ℝ) (hb : Measurable b) {x : V} (hx : x ≠ 0) :
    (∫⁻ σ, ENNReal.ofReal (b (project x σ)) ∂angular) = angleMass b := by
  have hp : Measurable (fun σ : Direction => inner ℝ x σ.val / ‖x‖) := by
    apply Continuous.measurable
    apply Continuous.div_const
    fun_prop
  have hf : Measurable (fun t => ENNReal.ofReal (b t)) := hb.ennreal_ofReal
  have h := lintegral_map (μ := angular) hf hp
  rw [angular_marginal x hx, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

theorem observe_incoming (γ : ℝ) (b : ℝ → ℝ) (hb : Measurable b) (g : Gas) :
    observe (grad γ b) g (fun p => ENNReal.ofReal (incoming p)) =
      ∫⁻ v, ∫⁻ w, speedPower γ v w * ENNReal.ofReal (g v * g w) * angleMass b := by
  unfold observe
  apply lintegral_congr_ae
  filter_upwards with v
  apply lintegral_congr_ae
  have hne : ∀ᵐ w : V ∂volume, w ≠ v := by
    simp [ae_iff]
  filter_upwards [hne] with w hw
  rw [← angular_mass b hb (sub_ne_zero.mpr hw.symm), ← lintegral_const_mul']
  · apply lintegral_congr_ae
    filter_upwards with σ
    change ENNReal.ofReal (‖v - w‖ ^ γ * b (project (v - w) σ)) *
        ENNReal.ofReal (g v * g w) =
      ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (g v * g w) *
        ENNReal.ofReal (b (project (v - w) σ))
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (v - w)) γ)]
    exact mul_right_comm _ _ _
  · unfold speedPower
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end Matter
end

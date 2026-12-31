-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxEnergyLimit
public import Matter.Proofs.ApproxCapRate
public import Matter.Proofs.WeakMass

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {g : Gas} {J : ℝ → ℝ} {ν : ℝ → P} {t T : ℝ}

theorem mass_limit (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (ht : t ∈ Icc 0 T) : (ν t : Measure V).real univ ≤ mass g + J T := by
  obtain ⟨_,hp⟩ := from_radial constant_test
  have h := (obs_cont hp).continuousAt.tendsto.comp (hν t ht.1)
  have hu : observation (fun _ => (1:ℝ)) (ν t) ≤ mass g + J T := by
    apply le_of_tendsto h
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).filter_mono
      U_le] with n hn
    obtain ⟨hs,hb,hF⟩ := good_time hg hj ht hn
    change observation _ (F g J n t) ≤ _
    rw [observation,hF,integral_const,smul_eq_mul,mul_one]
    exact hb
  simpa [observation,integral_const] using hu

theorem time_vanish (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (ht : 0 ≤ T) :
    Tendsto (fun n => ∫ t in Icc 0 T, weakRate osc (cap n) (ν t)) atTop (𝓝 0) := by
  obtain ⟨C,hp⟩ := cap_probes
  let M := mass g + J T
  let B := M^2*C + 2*M*energy g
  have hB : 0 ≤ M := ENNReal.toReal_nonneg.trans
    (mass_limit hg hj hν (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩))
  have he (n : ℕ) : IntegrableOn (fun t : ℝ => weakRate osc (cap n) (ν t)) (Icc 0 T) :=
    (balance hg hj hν _ (cap_test n) _ ht).1
  have h : Tendsto (fun n => ∫ t in Icc 0 T, weakRate osc (cap n) (ν t)) atTop
      (𝓝 (∫ _ in Icc 0 T, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (he n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t hx
      have hm := mass_limit hg hj hν hx
      have hE := finite_energy hg hj hν hx.1
      exact (cap_rate_bound (hp n) hE.1).trans (add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hm 2) (hp n).nn)
        (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hE.2
          (integral_nonneg e_nn) (by positivity)))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t hx
      exact cap_rate_zero (finite_energy hg hj hν hx.1).1
  simpa only [integral_zero] using h

theorem conserved (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (ht : 0 ≤ t) : (∫ v, e v ∂(ν t : Measure V)) = energy g := by
  have h := cap_tends (finite_energy hg hj hν ht).1
  have h0 := initial_state hg hj
  have hl := (cap_tends h0.ki).add ((time_vanish hg hj hν ht).const_mul (1/2:ℝ))
  rw [h0.en,mul_zero,add_zero] at hl
  refine tendsto_nhds_unique h (hl.congr' (Eventually.of_forall fun n => ?_))
  have he := (balance hg hj hν _ (cap_test n) t ht).2
  rw [cap_zero,zero_mul,add_zero,← law_int hg] at he
  exact he.symm

theorem conserved_extended (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (ht : 0 ≤ t) :
    (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂(ν t : Measure V)) = ENNReal.ofReal (energy g) := by
  rw [← conserved hg hj hν ht,ofReal_integral_eq_lintegral_ofReal
    (finite_energy hg hj hν ht).1 (ae_of_all _ e_nn)]
  rfl

end Approx

end Matter
end

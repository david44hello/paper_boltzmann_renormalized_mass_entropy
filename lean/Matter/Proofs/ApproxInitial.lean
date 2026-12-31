-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxWeight
public import Matter.Proofs.DensityLaw

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

def e (v : V) := ‖v‖^2
@[fun_prop] theorem e_cont : Continuous e := by unfold e; fun_prop
theorem e_nn (v : V) : 0 ≤ e v := sq_nonneg _
@[simp] theorem e_zero : e 0 = 0 := by simp [e]

structure State (g : Gas) (J : ℝ → ℝ) (t : ℝ) (μ : Measure V) : Prop where
  fin : IsFiniteMeasure μ
  iso : Isotropic μ
  mass_eq : μ.real univ = mass g + J t
  ki : Integrable e μ
  en : (∫ v, e v ∂μ) = energy g

variable {g : Gas} {J : ℝ → ℝ}

theorem law_isotropic (hg : Initial g) : Isotropic (law g) := by
  intro R
  obtain ⟨f,hf⟩ := hg.2.1
  refine invariant_density R.measurePreserving hg.2.2.1.aemeasurable.ennreal_ofReal ?_
  filter_upwards [hf,R.measurePreserving.quasiMeasurePreserving.ae hf] with x hx hr
  change g (R x) = _ at hr
  rw [hr,hx,LinearIsometryEquiv.norm_map]

theorem law_int (hg : Initial g) (φ : Gas) :
    (∫ v, φ v ∂law g) = ∫ v, φ v * g v := by
  have h := hg.2.2.1.aemeasurable.ennreal_ofReal
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul₀ h (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hg.1] with x hx
  rw [smul_eq_mul,ENNReal.toReal_ofReal hx,mul_comm]

theorem initial_state (hg : Initial g) (hj : Injection J) : State g J 0 (law g) := by
  have htop : ∀ᵐ v, ENNReal.ofReal (g v) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨?_,law_isotropic hg,?_,?_,?_⟩
  · constructor
    unfold law
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg.2.2.1 hg.1]
    exact ENNReal.ofReal_lt_top
  · rw [law_mass _ hg.2.2.1 hg.1,hj.2.2,add_zero]
  · unfold law
    rw [integrable_withDensity_iff_integrable_smul₀' hg.2.2.1.aemeasurable.ennreal_ofReal htop]
    apply Integrable.congr hg.2.2.2.2
    filter_upwards [hg.1] with x hx
    rw [smul_eq_mul,ENNReal.toReal_ofReal hx,mul_comm]
    rfl
  · exact law_int hg e

end Approx

end Matter
end

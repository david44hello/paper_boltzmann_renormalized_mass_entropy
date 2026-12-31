-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxEnergyCut
public import Matter.Proofs.ApproxKernel
public import Matter.Proofs.ApproxTight

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

theorem cap_dom {C : ℝ} {n : ℕ} (hp : Probe (cap n) C) (x : Triple) :
    |k (cap n) x| ≤ C + e₂ x.1 := by
  have hC := hp.nn
  have h1 : e (v₁ x) + e (v₂ x) = e₂ x.1 := rfl
  have h2 : e (v₃ x) + e (v₄ x) = e₂ x.1 := conservation_energy _ _ _
  rcases le_total (speed x) 1 with hs | hs
  · exact (k_small hp x hs).trans ((mul_le_of_le_one_right hC hs).trans
      (le_add_of_nonneg_right (add_nonneg (e_nn _) (e_nn _))))
  rw [k,osc_shape.2.2.1 _ hs,one_mul,diff]
  apply abs_le.mpr
  constructor
  · linarith only [h1,hC,cap_le n (v₁ x),cap_le n (v₂ x),cap_nn n (v₃ x),cap_nn n (v₄ x)]
  · linarith only [h2,hC,cap_le n (v₃ x),cap_le n (v₄ x),cap_nn n (v₁ x),cap_nn n (v₂ x)]

theorem cap_vanish (x : Triple) : ∀ᶠ n in atTop, k (cap n) x = 0 := by
  filter_upwards [cap_event (v₁ x),cap_event (v₂ x),cap_event (v₃ x),cap_event (v₄ x)]
    with n h1 h2 h3 h4
  have he : e (v₃ x) + e (v₄ x) = e (v₁ x) + e (v₂ x) := conservation_energy _ _ _
  rw [k,diff,h1,h2,h3,h4,he]
  ring

variable {μ : Measure V} [IsFiniteMeasure μ]

theorem cap_rate_zero (hi : Integrable e μ) :
    Tendsto (fun n => weakRate osc (cap n) μ) atTop (𝓝 0) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let : IsFiniteMeasure (trials μ) := by unfold trials; infer_instance
  obtain ⟨C,hp⟩ := cap_probes
  have hb : Integrable (fun x => C + e₂ x.1) (trials μ) :=
    (integrable_const _).add ((pair_moment hi).1.comp_fst angular)
  have ht : Tendsto (fun n => ∫ x, k (cap n) x ∂trials μ) atTop
      (𝓝 (∫ _ : Triple, (0:ℝ) ∂trials μ)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n => (k_cont (hp n)).aestronglyMeasurable) hb
      (fun n => ae_of_all _ (cap_dom (hp n))) (ae_of_all _ fun x =>
        tendsto_const_nhds.congr' ((cap_vanish x).mono fun _ h => h.symm))
  simp only [integral_zero] at ht
  simp_rw [← rate_weak (hp _) μ]
  exact ht

theorem cap_rate_bound {C : ℝ} {n : ℕ} (hp : Probe (cap n) C) (hi : Integrable e μ) :
    |weakRate osc (cap n) μ| ≤ (μ.real univ)^2 * C +
      2 * μ.real univ * (∫ v, e v ∂μ) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let : IsFiniteMeasure (trials μ) := by unfold trials; infer_instance
  obtain ⟨hi',he⟩ := pair_moment hi
  have hi'' : Integrable (fun x : Triple => e₂ x.1) (trials μ) := hi'.comp_fst _
  have hm : (trials μ).real univ = (μ.real univ)^2 := by
    rw [trials,← univ_prod_univ,measureReal_prod_prod,pair_mass,
      show angular.real univ = 1 from probReal_univ,mul_one]
  rw [← rate_weak hp,rate,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := k (cap n)) (g := fun x : Triple => C + e₂ x.1)
    ((integrable_const C).add hi'') (ae_of_all _ (cap_dom hp))).trans_eq ?_
  rw [integral_add (integrable_const _) hi'', integral_const,hm,smul_eq_mul,trials,
    integral_fun_fst,show angular.real univ = 1 from probReal_univ,one_smul,he]

end Approx

end Matter
end

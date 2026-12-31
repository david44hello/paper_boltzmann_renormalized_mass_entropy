-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {φ : Gas} {C : ℝ}

theorem kernel_as_mean (h : Probe φ C) (v w : V) :
    kernelTest osc φ v w = ∫ σ, k φ ((v,w),σ) ∂angular := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have he : (fun σ => k φ ((v,w),σ)) = fun σ => osc ‖v-w‖ *
      (φ (left v w σ) + φ (right v w σ) - φ v - φ w) := rfl
  rw [he,integral_const_mul]
  by_cases hv : v = w
  · simp [kernelTest,hv,left,right, ← two_smul ℝ, smul_smul]
    <;> norm_num
    right; ring
  obtain ⟨M,hM⟩ := h.bounded
  have hc := h.cont.measurable
  have h1 : Integrable (fun σ => φ (left v w σ)) angular :=
    int_bdd (hc.comp (show Measurable (left v w) by unfold left; fun_prop)) (fun _ => hM _)
  have h2 : Integrable (fun σ => φ (right v w σ)) angular :=
    int_bdd (hc.comp (show Measurable (right v w) by unfold right; fun_prop)) (fun _ => hM _)
  have hi : Integrable (fun σ => φ (left v w σ) + φ (right v w σ)) angular := h1.add h2
  have hi' : Integrable (fun σ => φ (left v w σ) + φ (right v w σ) - φ v) angular :=
    hi.sub (integrable_const _)
  rw [kernelTest,ite_eq_right hv,integral_sub hi' (integrable_const _),
      integral_sub hi (integrable_const _), integral_const, integral_const, probReal_univ,
      one_smul,one_smul]

theorem kernel_regular (h : Probe φ C) : Continuous (Function.uncurry (kernelTest osc φ)) ∧
    ∃ B : ℝ, ∀ p : Phase, |kernelTest osc φ p.1 p.2| ≤ B := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  obtain ⟨B,_,hb,_⟩ := k_bounds h
  have hc := k_cont h
  constructor
  · have he : Function.uncurry (kernelTest osc φ) =
        fun p => ∫ σ, k φ (p,σ) ∂angular := funext fun p => kernel_as_mean h p.1 p.2
    rw [he]
    exact continuous_of_dominated
      (fun p => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun σ => hb (p,σ)) (integrable_const B)
      (ae_of_all _ fun σ => hc.comp (continuous_id.prodMk continuous_const))
  · refine ⟨B,fun p => ?_⟩
    rw [kernel_as_mean h,← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := angular) (f := fun σ => k φ (p,σ))
      (C := B) (ae_of_all _ fun σ => hb (p,σ))

theorem rate_as_pair (h : Probe φ C) (μ : Measure V) [IsFiniteMeasure μ] :
    rate φ μ = ∫ p, Function.uncurry (kernelTest osc φ) p ∂μ.prod μ := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  obtain ⟨B,_,hb,_⟩ := k_bounds h
  rw [rate,trials,integral_prod _ (int_bdd (k_cont h).measurable hb)]
  exact integral_congr_ae (ae_of_all _ fun p => (kernel_as_mean h p.1 p.2).symm)

theorem rate_weak (h : Probe φ C) (μ : Measure V) [IsFiniteMeasure μ] :
    rate φ μ = weakRate osc φ μ := by
  obtain ⟨hc,B,hb⟩ := kernel_regular h
  rw [rate_as_pair h,integral_prod _ (int_bdd hc.measurable hb)]
  rfl

end Approx

end Matter
end

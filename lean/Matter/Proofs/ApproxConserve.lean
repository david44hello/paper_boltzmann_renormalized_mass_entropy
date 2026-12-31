-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxInitial
public import Matter.Proofs.ApproxStepFormula

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {μ : Measure V} [IsFiniteMeasure μ] {g : Gas} {J : ℝ → ℝ} {s t j : ℝ} {p : ℝ → ℝ}

theorem step_mass (hp : Permit (μ.real univ) p) (hj : 0 ≤ j) :
    IsFiniteMeasure (step μ p j) ∧ (step μ p j).real univ = μ.real univ + j := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let : IsFiniteMeasure (trials μ) := by unfold trials; infer_instance
  obtain ⟨h1,h2⟩ := step_formula hp hj (φ := fun _ => (1 : ℝ)) measurable_const
    (integrable_const _) (integrable_const _) (integrable_const _)
  have hi := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1
  refine ⟨hi,?_⟩
  simpa [diff,integral_const] using h2

theorem step_energy (hp : Permit (μ.real univ) p) (hj : 0 ≤ j) (hi : Integrable e μ) :
    Integrable e (step μ p j) ∧ (∫ v, e v ∂step μ p j) = ∫ v, e v ∂μ := by
  have he (x : Triple) : e (v₃ x) + e (v₄ x) = e (v₁ x) + e (v₂ x) :=
    conservation_energy _ _ _
  have hd (x : Triple) : diff e x = 0 := by rw [diff,he]; ring
  obtain ⟨h1,h2⟩ := before_int hi
  have hs := h1.add h2
  have h3 : Integrable (e ∘ v₃) (trials μ) := by
    apply hs.mono' (e_cont.measurable.comp meas₃).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (e_nn _)]
    exact (le_add_of_nonneg_right (e_nn (v₄ x))).trans_eq (he x)
  have h4 : Integrable (e ∘ v₄) (trials μ) := by
    apply hs.mono' (e_cont.measurable.comp meas₄).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (e_nn _)]
    exact (le_add_of_nonneg_left (e_nn (v₃ x))).trans_eq (he x)
  simpa [hd] using step_formula hp hj e_cont.measurable hi h3 h4

theorem advance (h : State g J s μ) (hp : Permit (μ.real univ) p) (hj : J s ≤ J t) :
    State g J t (step μ p (J t - J s)) := by
  let : IsFiniteMeasure μ := h.fin
  obtain ⟨hf,hm⟩ := step_mass hp (sub_nonneg.mpr hj)
  obtain ⟨hi,he⟩ := step_energy hp (sub_nonneg.mpr hj) h.ki
  refine ⟨hf,step_iso h.iso hp _,?_,hi,he.trans h.en⟩
  rw [hm,h.mass_eq]; ring

end Approx

end Matter
end

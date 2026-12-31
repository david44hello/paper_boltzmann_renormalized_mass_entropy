-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Gibbs
public import Matter.Proofs.Tangent

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Strict increase from the two moment constraints alone. This also proves
that the entropy after adding mass has finite negative part. -/
theorem increase_of_mass {g f : Gas} {a c : ℝ} (ha : (Real.exp 1)⁻¹ ≤ a)
    (hg : g =ᵐ[volume] Maxwell a c 0) (hi : Integrable g) (he : kinetic g)
    (hf : ∀ᵐ v, 0 ≤ f v) (hj : Integrable f) (hu : kinetic f)
    (hm : mass g < mass f) (hE : energy f = energy g) :
    DefinedH volume (logDensity f) ∧ extendedH volume (logDensity g) <
      extendedH volume (logDensity f) := by
  obtain ⟨hlog, hglog⟩ := gaussian_log ha hg
  have hfg : Integrable (logDensity g) := gaussian_finite hi he hglog
  refine ⟨tangent_lower hf hj hu hi hglog, ?_⟩
  unfold extendedH
  rw [ite_eq_left hfg]
  by_cases hh : Integrable (logDensity f)
  · rw [ite_eq_left hh]
    exact EReal.coe_lt_coe_iff.mpr
      (strict_gibbs volume f g (fun v => ‖v‖ ^ 2) (Real.log a) c hglog hlog
        hf hj hi hu he hE hm hh)
  · rw [ite_eq_right hh]
    exact EReal.coe_lt_top _

/-- Corollary 1.4, including the peak threshold and infinite-entropy cases. -/
theorem corollary_1_4 : HFailure := by
  intro g J f a c init _ ha hg h t ht hJ
  obtain ⟨B, sol, _, laws⟩ : ∃ B, Creation B g J f := by
    rcases h with h | ⟨γ, _, _, h, _⟩
    · exact ⟨oscillating, h⟩
    · exact ⟨power γ, h⟩
  obtain ⟨_, hm, he, heq⟩ := laws t ht
  exact increase_of_mass ha hg init.2.2.1 init.2.2.2.2 (sol.nonneg t ht)
    (sol.integrable t ht) he (hm.symm ▸ lt_add_of_pos_right _ hJ) heq
end Matter
end

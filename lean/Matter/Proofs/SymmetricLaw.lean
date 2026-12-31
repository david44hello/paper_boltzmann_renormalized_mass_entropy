-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.PairLawExist
public import Matter.Proofs.PairLawTransfer
public import Matter.Proofs.PairTime
public import Matter.Proofs.PairSwap
public import Matter.Proofs.LawInvariant
public import Matter.Proofs.BorelTrajectory
public import Matter.Proofs.BorelAngular
public import Matter.Proofs.CutSlice

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Measurable versions of the angular factor and density suffice to
construct the measure of the four values. Its two symmetries therefore
hold for the original data, including kernels which vanish on sets of
positive angular measure. -/
theorem symmetric_law {Ω : Region} {T s t γ : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) (Icc 0 T) F)
    (hs : 0 ≤ s) (ht : t ≤ T) :
    ∃ (ν : Measure Quad) (c : ℝ → ℝ) (G : Trajectory),
      Measurable c ∧ Measurable (Function.uncurry G) ∧ (∀ t p, 0 ≤ G t p) ∧
      PairLaw Ω (grad γ c) G s t ν ∧ PairLaw Ω (grad γ b) F s t ν ∧ PairSymmetry ν := by
  obtain ⟨c, hc, hb'⟩ := borel_angle hb
  obtain ⟨G₀, hG₀, hF⟩ := borel_trajectory sol
  let G : Trajectory := fun u p => max 0 (G₀ u p)
  have hG : Measurable (Function.uncurry G) := measurable_const.max hG₀
  have hGp (u : ℝ) (p : Phase) : 0 ≤ G u p := le_max_left _ _
  have hB : Measurable (fun z : (V × V) × Direction => grad γ c z.1.1 z.1.2 z.2) := by
    unfold grad
    apply Measurable.mul
    · fun_prop
    · apply hc.comp
      fun_prop
  have hg (u : ℝ) (x : V) : Measurable (slice (G u) x) :=
    hG.comp (show Measurable (fun v : V => (u, x, v)) by fun_prop)
  obtain ⟨ν, hν⟩ := pair_law_exists Ω (grad γ c) G s t hB hG
  refine ⟨ν, c, G, hc, hG, hGp, hν, pair_law_transfer ?_ hν, ?_, ?_⟩
  · have hF' := hF.filter_mono (ae_mono (subtime s t T hs ht))
    filter_upwards [hF', slice_nonnegative sol hs ht] with u hu hpos
    filter_upwards [hu, hpos] with x hx hp
    have hpost := post_eventual (fun v => 0 ≤ F u (x,v)) hp
    filter_upwards [hx, hb', hpost] with v hv hvb hvp
    filter_upwards [hv, hvb, hvp] with w hw hwb hwp
    filter_upwards [hw, hwb, hwp] with σ hσ hσb hσp
    obtain ⟨hx, hy, hu, hw⟩ := hσ
    obtain ⟨px, py, pu, pw⟩ := hσp
    simp only [grad, hσb, valuesAt, slice, G, ← hx, ← hy, ← hu, ← hw,
      max_eq_right px, max_eq_right py, max_eq_right pu, max_eq_right pw, and_self]
  · apply pair_law_invariant hν (by unfold flipTime; fun_prop)
    exact fun u x h hh => observe_time γ c _ h hc (hg u x) hh
  · apply pair_law_invariant hν (by unfold flipParticles; fun_prop)
    exact fun u x h hh => observe_swap γ c _ h hc (hg u x) hh

end Matter
end

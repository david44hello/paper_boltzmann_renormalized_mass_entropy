-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem pair_law_invariant {Ω : Region} {B : Kernel} {F : Trajectory} {s t : ℝ}
    {ν : Measure Quad} (hν : PairLaw Ω B F s t ν)
    {r : Quad → Quad} (hr : Measurable r)
    (he : ∀ u x (h : Quad → ℝ≥0∞), Measurable h →
      observe B (slice (F u) x) (h ∘ r) = observe B (slice (F u) x) h) :
    Measure.map r ν = ν := by
  apply Measure.ext
  intro A hA
  let h : Quad → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hm : Measurable h := measurable_const.indicator hA
  have htest : (∫⁻ p, h p ∂Measure.map r ν) = ∫⁻ p, h p ∂ν := by
    rw [lintegral_map hm hr]
    change (∫⁻ p, (h ∘ r) p ∂ν) = ∫⁻ p, h p ∂ν
    rw [hν (h ∘ r) (hm.comp hr), hν h hm]
    unfold totalObs
    refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
    refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
    exact he u x h hm
  simpa [h, lintegral_indicator hA] using htest

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem translate_limit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {g : X → ℝ}
    (hi : Integrable g μ) (T : V → X → X)
    (hc : Continuous (Function.uncurry T)) (hz : ∀ x, T 0 x = x)
    (hp : ∀ a, MeasurePreserving (T a) μ μ) :
    Tendsto (fun a => ∫⁻ p, ‖g (T a p) - g p‖ₑ ∂μ) (𝓝 0) (𝓝 0) := by
  let F : C(V, C(X,X)) := (ContinuousMap.mk (Function.uncurry T) hc).curry
  have hi' (a : V) : Integrable (g ∘ T a) μ := (hp a).integrable_comp_of_integrable hi
  have hf : Continuous (fun a => Lp.compMeasurePreserving (F a) (hp a) (hi.toL1 g)) :=
    (continuous_const (y := hi.toL1 g)).compMeasurePreservingLp F.continuous hp (by simp)
  have h (a : V) : Lp.compMeasurePreserving (F a) (hp a) (hi.toL1 g) =
      (hi' a).toL1 (g ∘ T a) := by rfl
  simp_rw [h] at hf
  have hlim := (hf.tendsto 0).edist (tendsto_const_nhds (x := hi.toL1 g))
  have heq (a : V) : edist ((hi' a).toL1 (g ∘ T a)) (hi.toL1 g) =
      ∫⁻ p, ‖g (T a p) - g p‖ₑ ∂μ := by
    rw [Integrable.edist_toL1_toL1]
    simp only [Function.comp_apply,eDist_eq_eNorm_sub]
  simp only [heq,hz,sub_self,enorm_zero,lintegral_zero] at hlim
  exact hlim

end Matter
end

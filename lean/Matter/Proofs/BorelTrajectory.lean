-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange
public import Matter.Proofs.GeneralExchange
public import Matter.Proofs.PositivePost

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem borel_trajectory {Ω : Region} {B : Kernel} {T : ℝ} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) :
    ∃ G : Trajectory, Measurable (Function.uncurry G) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space Ω,
      ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂angular, F t (x,v) = G t (x,v) ∧ F t (x,w) = G t (x,w) ∧
        F t (x,left v w σ) = G t (x,left v w σ) ∧
        F t (x,right v w σ) = G t (x,right v w σ) := by
  let G : Trajectory := Function.curry (sol.measurable.mk (Function.uncurry F))
  refine ⟨G, sol.measurable.stronglyMeasurable_mk.measurable, ?_⟩
  have h : ∀ᵐ z : ℝ × Phase ∂(volume.restrict (Icc 0 T)).prod (volume : Measure Phase),
      F z.1 z.2 = G z.1 z.2 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Phase)), Measure.prod_restrict]
    exact sol.measurable.ae_eq_mk
  have hspace : space Ω ≤ (volume : Measure V) := by
    cases Ω with
    | whole => exact le_rfl
    | box d => exact Measure.restrict_le_self
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  change ∀ᵐ p ∂(volume : Measure V).prod (volume : Measure V), F t p = G t p at ht
  have hx : ∀ᵐ x ∂space Ω, ∀ᵐ v, F t (x,v) = G t (x,v) :=
    (Measure.ae_ae_of_ae_prod ht).filter_mono (ae_mono hspace)
  filter_upwards [hx] with x hv
  exact post_eventual (fun v => F t (x,v) = G t (x,v)) hv

end Matter
end

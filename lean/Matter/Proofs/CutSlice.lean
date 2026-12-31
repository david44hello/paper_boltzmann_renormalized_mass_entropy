-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem slice_nonnegative {Ω : Region} {B : Kernel} {F : Trajectory} {s t T : ℝ}
    (sol : Solution Ω B (Icc 0 T) F) (hs : 0 ≤ s) (ht : t ≤ T) :
    ∀ᵐ u ∂volume.restrict (Icc s t), ∀ᵐ x ∂space Ω, ∀ᵐ v : V, 0 ≤ F u (x,v) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have h : ∀ᵐ p ∂(volume : Measure V).prod (volume : Measure V), 0 ≤ F u p :=
    sol.nonneg u ⟨hs.trans hu.1, hu.2.trans ht⟩
  have hle : space Ω ≤ (volume : Measure V) := by
    cases Ω with
    | box d => exact Measure.restrict_le_self
    | whole => exact le_rfl
  exact (Measure.ae_ae_of_ae_prod h).filter_mono (ae_mono hle)

theorem subtime (s t T : ℝ) (hs : 0 ≤ s) (ht : t ≤ T) :
    (volume : Measure ℝ).restrict (Icc s t) ≤ volume.restrict (Icc 0 T) := by
  exact Measure.restrict_mono (Icc_subset_Icc hs ht) le_rfl

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.SlabCount
public import Matter.Rates

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

/-- Reduction to one-dimensional velocity sections. This remaining step
asks for the scalar equation and the identification of two nonnegative
integrals, allowing infinity on both sides. -/
def ToLines : Prop :=
  ∀ F, Solution circle hard univ F → Steady F → totalEnergy circle (F 0) ≠ ⊤ →
    ∃ f : Profile, Medium (-1) 2 f ∧ LineData f ∧
      (∀ᵐ x, f x =ᵐ[volume] f (x+2)) ∧ number circle hard F 0 1 = lossSum 0 1 f f

theorem count_of_lines (lines : ToLines) : SteadyCount := by
  intro F sol steady he
  obtain ⟨f,h,hd,hp,e⟩ := lines F sol steady he
  rw [e]
  exact slab_count h hd hp

end Slab

end Matter
end

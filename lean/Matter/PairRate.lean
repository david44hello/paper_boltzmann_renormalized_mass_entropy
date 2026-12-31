-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def timePhase (Ω : Region) (s t : ℝ) : Measure SpaceTime :=
  (volume.restrict (Icc s t)).prod (phase Ω)

def eventRate (B : Kernel) (F : Trajectory) (gain : Bool) (z : SpaceTime) : ℝ≥0∞ :=
  collision B (slice (F z.1) z.2.1) gain z.2.2

def productAt (gain : Bool) (p : Quad) : ℝ :=
  if gain then outgoing p else incoming p

def RateLaw (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ) (ν : Measure Quad) : Prop :=
  ∀ (gain : Bool) (β : ℝ → ℝ≥0∞), Measurable β → (∀ r, β r ≠ ⊤) →
    (∫⁻ p, ENNReal.ofReal (productAt gain p) * β p.1.1 ∂ν) =
      ∫⁻ z, eventRate B F gain z * β (F z.1 z.2) ∂timePhase Ω s t

end Matter
end

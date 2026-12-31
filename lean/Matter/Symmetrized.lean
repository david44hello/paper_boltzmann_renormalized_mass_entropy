-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Regularization

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Values of the density at the incoming and outgoing velocities. -/
abbrev Quad := (ℝ × ℝ) × (ℝ × ℝ)

def admissiblePair (p : Quad) : Prop :=
  0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2

def crossTerm (p : Quad) : ℝ :=
  min (p.1.1*p.2.1 + p.1.2*p.2.2) (p.1.1*p.2.2 + p.1.2*p.2.1)

def pairLog (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  let C := clip (Real.exp (-(n:ℝ))) (Real.exp (n:ℝ))
  Real.log (C p.1 * C p.2)

def symCut (n : ℕ) (p : Quad) : ℝ :=
  (p.1.1 * p.1.2 - p.2.1 * p.2.2) * (pairLog n p.1 - pairLog n p.2)

def symD (p : Quad) : ℝ≥0∞ :=
  diss (p.1.1 * p.1.2) (p.2.1 * p.2.2)

end Matter
end

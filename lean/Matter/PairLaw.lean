-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Symmetrized

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def valuesAt (g : Gas) (v w : V) (σ : Direction) : Quad :=
  ((g v, g w), (g (left v w σ), g (right v w σ)))

def observe (B : Kernel) (g : Gas) (h : Quad → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (B v w σ) * h (valuesAt g v w σ) ∂angular

def totalObs (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ) (h : Quad → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u in Icc s t, ∫⁻ x, observe B (slice (F u) x) h ∂space Ω

def PairLaw (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ) (ν : Measure Quad) : Prop :=
  ∀ h : Quad → ℝ≥0∞, Measurable h →
    (∫⁻ p, h p ∂ν) = totalObs Ω B F s t h

def flipTime (p : Quad) : Quad := (p.2, p.1)
def flipParticles (p : Quad) : Quad := (p.1.swap, p.2.swap)

def incoming (p : Quad) := p.1.1 * p.1.2
def outgoing (p : Quad) := p.2.1 * p.2.2

def cutLog (n : ℕ) (r : ℝ) :=
  Real.log (clip (Real.exp (-(n:ℝ))) (Real.exp (n:ℝ)) r)

def momCut (n : ℕ) (p : Quad) := (incoming p - outgoing p) * cutLog n p.1.1

def PairSymmetry (ν : Measure Quad) : Prop :=
  Measure.map flipTime ν = ν ∧ Measure.map flipParticles ν = ν

end Matter
end

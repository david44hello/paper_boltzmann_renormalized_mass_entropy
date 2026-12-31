-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

abbrev smoothOrder : WithTop ℕ∞ := ↑(⊤ : ℕ∞)

def testTime (T : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ smoothOrder ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioo 0 T

def scalarEquation (T : ℝ) (q R : ℝ → ℝ) : Prop :=
  ∀ ρ, testTime T ρ → (∫ u in Icc 0 T, q u * deriv ρ u + R u * ρ u) = 0

def stream (φ : Phase → ℝ) (p : Phase) : ℝ :=
  fderiv ℝ φ p (p.2, 0)

def weakTime (Ω : Region) (B : Kernel) (F : Trajectory)
    (β : ℝ → ℝ) (φ : Phase → ℝ) (u : ℝ) : ℝ :=
  ∫ p, β (F u p) * φ p ∂phase Ω

def weakFlux (Ω : Region) (B : Kernel) (F : Trajectory)
    (β : ℝ → ℝ) (φ : Phase → ℝ) (u : ℝ) : ℝ :=
  ∫ p, β (F u p) * stream φ p +
    deriv β (F u p) * Q B (slice (F u) p.1) p.2 * φ p ∂phase Ω

def qRate (B : Kernel) (F : Trajectory) (z : SpaceTime) : ℝ :=
  Q B (slice (F z.1) z.2.1) z.2.2

def massApprox (n : ℕ) (x : ℝ) : ℝ :=
  ((n:ℝ)+1) * Real.arctan (x / ((n:ℝ)+1))

def ramp (a δ u : ℝ) := Real.smoothTransition ((u-a)/δ)

def timeCut (s t δ u : ℝ) := ramp (s+δ) δ u - ramp (t-2*δ) δ u

def ScalarBalance (Ω : Region) (B : Kernel) (F : Trajectory) (T : ℝ) : Prop :=
  ∀ β : ℝ → ℝ, Allowed β → β 0 = 0 → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    (∫ p, β (F t p) ∂phase Ω) - (∫ p, β (F s p) ∂phase Ω) =
      ∫ z, deriv β (F z.1 z.2) * qRate B F z ∂timePhase Ω s t

def TransportStep : Prop :=
  ∀ (Ω : Region) (B : Kernel) (F : Trajectory) (T : ℝ),
    valid Ω → 0 ≤ T → Solution Ω B (Icc 0 T) F → EBound Ω F (Icc 0 T) →
    Integrable (qRate B F) (timePhase Ω 0 T) → ScalarBalance Ω B F T

def response (β : ℝ → ℝ) (F : Trajectory) (B : Kernel) (z : SpaceTime) :=
  deriv β (F z.1 z.2) * qRate B F z

def renorm (β : ℝ → ℝ) (F : Trajectory) (z : SpaceTime) := β (F z.1 z.2)

def BoundaryStep : Prop :=
  ∀ (Ω : Region) (B : Kernel) (F : Trajectory) (T : ℝ),
    valid Ω → 0 ≤ T → Solution Ω B (Icc 0 T) F →
    ∀ (β : ℝ → ℝ), Allowed β → β 0 = 0 →
    Integrable (renorm β F) (timePhase Ω 0 T) →
    Integrable (response β F B) (timePhase Ω 0 T) →
    ∀ ρ, testTime T ρ →
      (∫ z, renorm β F z * deriv ρ z.1 + response β F B z * ρ z.1 ∂timePhase Ω 0 T) = 0
end Matter
end

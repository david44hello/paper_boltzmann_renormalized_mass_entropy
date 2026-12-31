-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Regularization

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## Inputs for the finite-collision arguments -/

/-- Mass and the whole-space second moment, from the testing argument
with velocity cutoffs. -/
def MomentStep : Prop :=
  ∀ (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (T : ℝ),
    valid Ω → AngularCutoff b → 0 ≤ T → Solution Ω (grad γ b) (Icc 0 T) F →
    EBound Ω F (Icc 0 T) → number Ω (grad γ b) F 0 T ≠ ⊤ → PositionMoment Ω (F 0) →
    (∀ t ∈ Icc 0 T, totalMass Ω (F t) = totalMass Ω (F 0)) ∧
      ∀ t ∈ Icc 0 T, PositionMoment Ω (F t)

/-- The balance for the primitive regularizations. No spatial moment is needed. -/
def TestingStep : Prop :=
  ∀ (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (T : ℝ),
    valid Ω → AngularCutoff b → 0 ≤ T → Solution Ω (grad γ b) (Icc 0 T) F →
    EBound Ω F (Icc 0 T) → number Ω (grad γ b) F 0 T ≠ ⊤ →
    CutBalance Ω (grad γ b) F T

/-- Proposition 6.4 along the exponential cutoffs. -/
def LimitStep : Prop :=
  ∀ (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (T : ℝ),
    valid Ω → AngularCutoff b → 0 ≤ T → Solution Ω (grad γ b) (Icc 0 T) F →
    EBound Ω F (Icc 0 T) → number Ω (grad γ b) F 0 T ≠ ⊤ →
    CollisionLimit Ω (grad γ b) F T

def Detailed (B : Kernel) (g : Gas) : Prop :=
  ∀ᵐ v : V, ∀ᵐ w : V, ∀ᵐ σ ∂angular, 0 < B v w σ →
    g v * g w = g (left v w σ) * g (right v w σ)

def LocalBalance (Ω : Region) (B : Kernel) (F : Trajectory) (P : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 P), ∀ᵐ x ∂space Ω, Detailed B (slice (F t) x)

def RigidityStep : Prop :=
  ∀ (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (P : ℝ),
    valid Ω → AngularCutoff b → Solution Ω (grad γ b) univ F → EBound Ω F univ →
    0 < P → Repeats F P → number Ω (grad γ b) F 0 P ≠ ⊤ →
    LocalBalance Ω (grad γ b) F P → Equilibrium Ω F
/-- Measurability of the production integrands on the finite period,
stated at each integration level to make the use of zero integrals explicit. -/
def DissMeasurable (Ω : Region) (B : Kernel) (F : Trajectory) (P : ℝ) : Prop :=
  AEMeasurable (fun t => ∫⁻ x, dissipation B (slice (F t) x) ∂space Ω)
      (volume.restrict (Icc 0 P)) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 P),
    AEMeasurable (fun x => dissipation B (slice (F t) x)) (space Ω) ∧
    ∀ᵐ x ∂space Ω, let g := slice (F t) x
      let d := fun (v w : V) (σ : Direction) => ENNReal.ofReal (B v w σ) *
        diss (g v * g w) (g (left v w σ) * g (right v w σ))
      AEMeasurable (fun v => ∫⁻ w, ∫⁻ σ, d v w σ ∂angular) volume ∧
      ∀ᵐ v, AEMeasurable (fun w => ∫⁻ σ, d v w σ ∂angular) volume ∧
        ∀ᵐ w, AEMeasurable (d v w) angular

end Matter
end

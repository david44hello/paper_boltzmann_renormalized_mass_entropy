-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def posWeight (w : Gas) (x : V) := ‖x‖^2 * w x ^2
def weightedMoment (F : Trajectory) (W : Gas) (u : ℝ) := ∫ p : Phase, F u p * W p.1
def momentFlux (F : Trajectory) (W : Gas) (u : ℝ) :=
  ∫ p : Phase, F u p * fderiv ℝ W p.1 p.2

def fullTest (F : Trajectory) (B : Kernel) (T : ℝ) : Prop :=
  ∀ ρ, testTime T ρ → ∀ φ : State, ContDiff ℝ smoothOrder φ → HasCompactSupport φ →
    (∫ z, (F z.1 z.2 * deriv ρ z.1 + qRate B F z * ρ z.1) * φ z.2 +
      F z.1 z.2 * ρ z.1 * stream φ z.2 ∂timePhase .whole 0 T) = 0

def momentEquation (F : Trajectory) (T : ℝ) : Prop :=
  ∀ W : Gas, ContDiff ℝ smoothOrder W → HasCompactSupport W →
    scalarEquation T (weightedMoment F W) (momentFlux F W)

end Matter
end

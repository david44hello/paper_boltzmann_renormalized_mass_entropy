-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

abbrev Brick := Fin 3 → Bool

def move (k : Brick) : V :=
  WithLp.toLp 2 (fun i => if k i then (-1 : ℝ) else 0)

def shift (a : V) (z : SpaceTime) : SpaceTime :=
  (z.1, z.2.1 + a, z.2.2)

def tile1 (x : ℝ) := ramp (1/4) (1/2) (x+1) - ramp (1/4) (1/2) x
def tile (x : V) := ∏ i, tile1 (x i)

def cellBox (k : Brick) : Set V := {x | x - move k ∈ cube}
def bigBox : Set V := {x | ∀ i : Fin 3, x i ∈ Ico (-1:ℝ) 1}

def cylinder (T : ℝ) (S : Set V) : Set SpaceTime :=
  Icc 0 T ×ˢ (S ×ˢ (univ : Set V))

def periodicOn (T : ℝ) (H : SpaceTime → ℝ) : Prop :=
  ∀ k, ∀ᵐ z ∂timePhase (.box 3) 0 T, H (shift (move k) z) = H z

def cutoffIntegrand (H K : SpaceTime → ℝ) (φ : State) (z : SpaceTime) :=
  H z * φ z.2 + K z * stream φ z.2

def separableTest (w χ : Gas) (p : Phase) := w p.1 * χ p.2

def compactFlux (T : ℝ) (H K : SpaceTime → ℝ) : Prop :=
  ∀ φ : State, ContDiff ℝ smoothOrder φ → HasCompactSupport φ →
    ∫ z in Icc 0 T ×ˢ univ, cutoffIntegrand H K φ z = 0
end Matter
end

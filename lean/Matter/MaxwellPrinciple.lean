-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

abbrev Rotation := V ≃ₗᵢ[ℝ] V

def rotatePair (R : Rotation) (p : Phase) : Phase :=
  ((2:ℝ)⁻¹ • (p.1 + p.2 + R (p.1 - p.2)),
   (2:ℝ)⁻¹ • (p.1 + p.2 - R (p.1 - p.2)))

def smallTurn (δ : ℝ) (R : Rotation) : Prop :=
  ∀ x : V, ‖x‖ = 1 → ‖R x - x‖ < δ

def equalWeights (g : Gas) (R : Rotation) : Prop :=
  ∀ᵐ p : Phase, g (rotatePair R p).1 * g (rotatePair R p).2 = g p.1 * g p.2

def equalWeightsAll (g : Gas) (R : Rotation) : Prop :=
  ∀ p : Phase, g (rotatePair R p).1 * g (rotatePair R p).2 = g p.1 * g p.2

def sharedDirections (b : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ < δ →
    ∃ᶠ σ : Direction in ae angular, 0 < b (inner ℝ u σ.val) ∧ 0 < b (inner ℝ v σ.val)

def sphericalSums (p : Gas) : Prop :=
  ∀ z x y : V, ‖x‖ = ‖y‖ → p (z+x) + p (z-x) = p (z+y) + p (z-y)

def perpSums (p : Gas) : Prop :=
  ∀ z x y : V, inner ℝ x y = 0 → p (z+x+y) + p z = p (z+x) + p (z+y)

def weight (r : ℝ) (x : V) := Real.exp (- ‖r⁻¹ • x‖ ^ 2)
def blur (r : ℝ) (g : Gas) (x : V) := ∫ y, g y * weight r (x-y)

abbrev Params := ℝ × V × ℝ
def quad (c : Params) (x : V) := c.1 + inner ℝ c.2.1 x + c.2.2 * ‖x‖^2

end Matter
end

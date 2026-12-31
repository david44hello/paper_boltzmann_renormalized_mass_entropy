-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

abbrev PartnerSpace := V × Direction
def partnerMeasure : Measure PartnerSpace := volume.prod angular

def mid (v w : V) (σ : Direction) : Prop := |project (v-w) σ| ≤ 1/2

def bandSet (Z : Set V) (c : ℝ) (v : V) : Set PartnerSpace :=
  {p | p.1 ∈ Z ∧ c ≤ ‖v-p.1‖ ∧ mid v p.1 p.2}

def badPost (ε : ℝ) (S : Set V) (v : V) : Set PartnerSpace :=
  {p | mid v p.1 p.2 ∧ child ε v p.1 p.2 ∈ S}

def sparse (Z S : Set V) (c : ℝ) (v : V) : Set PartnerSpace :=
  bandSet Z c v \ (badPost 1 S v ∪ badPost (-1) S v)

def dissIntegrand (g : Gas) (v : V) (p : PartnerSpace) : ℝ≥0∞ :=
  ENNReal.ofReal (hard v p.1 p.2) * diss (g v * g p.1)
    (g (left v p.1 p.2) * g (right v p.1 p.2))

end Matter
end

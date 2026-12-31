-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ChildTail

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! # One spatial coordinate

Densities of descendants are nonnegative extended functions. In particular
none of the definitions below presupposes finite total collision rate. -/
namespace Slab

abbrev Cloud := V → ℝ≥0∞
abbrev Profile := ℝ → Cloud

def dens (u : Cloud) : ℝ≥0∞ := ∫⁻ v, u v
def speed (v : V) := ENNReal.ofReal ‖v‖
def moment (u : Cloud) : ℝ≥0∞ := ∫⁻ v, speed v * u v
def rate (f : Cloud) (v : V) : ℝ≥0∞ := ∫⁻ w, speed (v-w) * f w

/-- Follow the first particle through a collision. Symmetry of the
angular measure makes a random choice of child unnecessary. -/
def tagged (f u : Cloud) (v : V) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ σ, speed (v-w) * (u (left v w σ) * f (right v w σ)) ∂angular

def pathMass (ρ : ℝ → ℝ) (x y : ℝ) := ∫ z in uIcc x y, ρ z
def kernel (m : ℝ) : ℝ≥0∞ :=
  if m = 0 then ⊤ else ENNReal.ofReal (5 + 4 * Real.log (1/m))

def depth (ν : ℝ → V → ℝ) (x y : ℝ) (v : V) := pathMass (fun z => ν z v) x y
def startAt (a b : ℝ) (v : V) : ℝ := if 0 < v 0 then a else b
def endAt (a b : ℝ) (v : V) : ℝ := if 0 < v 0 then b else a
def survival (ν : ℝ → V → ℝ) (x y : ℝ) (v : V) :=
  ENNReal.ofReal (Real.exp (-(depth ν x y v / |v 0|)))

def inject (a b : ℝ) (ν : ℝ → V → ℝ) (f : Profile) : Profile :=
  fun x v => f (startAt a b v) v * survival ν x (startAt a b v) v

def carry (a b : ℝ) (ν : ℝ → V → ℝ) (p : Profile) : Profile :=
  fun x v => ∫⁻ y in uIcc (startAt a b v) x,
    p y v * ENNReal.ofReal (flightTime (depth ν x y) v)

def advance (a b : ℝ) (ν : ℝ → V → ℝ) (f u : Profile) : Profile :=
  inject a b ν f + carry a b ν (fun y => tagged (f y) (u y))

def lossSum (a b : ℝ) (f u : Profile) :=
  ∫⁻ x in Icc a b, ∫⁻ v, rate (f x) v * u x v

def exitFlux (a b : ℝ) (u : Profile) :=
  ∫⁻ v, ENNReal.ofReal |v 0| * u (endAt a b v) v

def entryFlux (a b : ℝ) (u : Profile) :=
  ∫⁻ v, ENNReal.ofReal |v 0| * u (startAt a b v) v

/-- All but a null set of the sections of a measurable profile. -/
def Borel (f : Profile) : Prop := Measurable (Function.uncurry f)

end Slab

end Matter
end

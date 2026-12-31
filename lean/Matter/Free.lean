-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## Straight characteristics and integer translations -/

abbrev Lattice := Fin 3 → ℤ

def grid (k : Lattice) : V := WithLp.toLp 2 fun i => (k i : ℝ)

def drift (a : V) (p : Phase) : Phase := (p.1 + a, p.2)

def boost (a : V) (p : Phase) : Phase := (p.1, p.2 + a)

def advect (φ : State) (z : SpaceTime) := φ (trav (-z.1) z.2)

def latticePeriodic (g : State) : Prop :=
  ∀ k : Lattice, ∀ᵐ p, g (drift (grid k) p) = g p

def advectedTest (φ : State) (ρ : ℝ → ℝ) (z : SpaceTime) :=
  ρ z.1 * advect φ z

def traces (G : Trajectory) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ᵐ p, G t (trav t p) = G 0 p

def uniformGas (F : Trajectory) (g : Gas) : Prop :=
  ∀ t, ∀ᵐ p, F t p = g p.2

def MaxwellStep : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ) (g : Gas), AngularCutoff b →
    Integrable g → Integrable (fun v => ‖v‖^2 * g v) → (∀ᵐ v, 0 ≤ g v) →
    (∀ᵐ v : V, ∀ᵐ w : V, ∀ᵐ σ ∂angular, 0 < grad γ b v w σ →
      g v * g w = g (left v w σ) * g (right v w σ)) →
    (∀ᵐ v, g v = 0) ∨ ∃ (a c : ℝ) (u : V), 0 < a ∧ 0 < c ∧ g =ᵐ[volume] Maxwell a c u

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Oscillating
public import Matter.Proofs.StrictIncrease
public import Matter.Proofs.EntropyMain
public import Matter.Proofs.PositionMoment
public import Matter.Proofs.GoodBound
public import Matter.Proofs.Measurable
public import Matter.Proofs.Homogeneity
public import Matter.Proofs.Maxwell
public import Matter.Proofs.RateMain
public import Matter.Proofs.LargeBound
public import Matter.Proofs.LevelTransport
public import Matter.Proofs.ProfileLines
public import Matter.Proofs.Cubic

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! # The compared statements -/

/-- Theorem 1.2. For every radial nonzero initial state with finite mass and energy and every continuous nondecreasing J with J(0) = 0, a radial renormalized solution for the oscillating kernel has mass increased by J and constant energy. -/
theorem oscillating_creation : OscCreation := 
  theorem_1_2

/-- Corollary 1.4. For a centered Maxwellian initial state with value at least 1/e at zero, the integral of f log f is larger than at the start at every time with J(t) > 0. This covers every solution with the properties in Theorem 1.1 or 1.2. Existence for the power law is outside this statement. -/
theorem strict_increase : HFailure := 
  corollary_1_4

/-- Theorem 1.8. The mass is constant and the entropy identity holds for renormalized solutions with bounded energy and finitely many collisions, with admissibility and finite production from an admissible start. -/
theorem entropy_identity : EntropyTheorem := 
  theorem_1_8 collision_moments collision_testing collision_limit

/-- Theorem 1.9. Periodic and steady solutions with finitely many collisions in a period are zero or a uniform Maxwellian. On the whole space they vanish. -/
theorem periodic_classification : PeriodicTheorem := 
  periodic_of_rigidity collision_testing collision_limit
    (rigidity_of_maxwell maxwell_classification)

/-- Theorem 1.10. Steady hard-sphere solutions in one periodic variable, given the characterization of linear transport along lines. -/
theorem one_variable (lin : LinearTraces) : OneVariable := 
  one_of_count periodic_classification (Slab.count_of_lines (Slab.lines_from_linear lin))

/-- Theorem 1.11. The collision bound in (i) and the four equivalent statements in (ii), given linear transport along lines and two estimates from the earlier paper on nonuniqueness. -/
theorem rate_and_equivalence (lin : LinearTraces) (bony : BonyCount) (point : PointLevels) : RateTheorem ∧ Equivalence := 
  theorem_1_11 high_density (crossing_from_inputs lin bony point) entropy_identity

/-- Corollary 7.1. Steady solutions in the periodic box with hard or moderately hard potentials, finite mass and energy and density in L³. -/
theorem cubic_density : CubicDensity := 
  corollary_7_1 periodic_classification

end Matter
end

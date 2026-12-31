-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Rates

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## Velocity cutoffs in the one-dimensional crossing argument

The two weighted counts below are the pointwise quantities of Section 9.3
of the earlier paper on nonuniqueness. The lower count requires both
velocities below the threshold. The upper count restricts just one. -/

def levels (F : Trajectory) (T : ℝ) (H : Gas → ℤ → ℝ≥0∞) (J : ℤ) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 T, ∫⁻ x, H (slice (F t) x) J ∂space circle

def decay (l : ℕ) : ℝ := (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ))

/-- The estimates at a fixed level. The first constant can depend on
the trajectory and time interval. The other two cannot. -/
def TransportLevels : Prop :=
  ∀ M E : ℝ, 0 ≤ M → 0 ≤ E → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ (F : Trajectory) (T : ℝ),
    0 ≤ T → Solution circle hard (Icc 0 T) F →
    (∀ t ∈ Icc 0 T, totalMass circle (F t) ≤ M) →
    (∀ t ∈ Icc 0 T, totalEnergy circle (F t) ≤ ENNReal.ofReal E) →
    totalD circle hard F 0 T ≠ ⊤ → ∃ A : ℝ, 0 ≤ A ∧ ∀ J : ℤ,
      levels F T upperCount J ≤ ENNReal.ofReal (A * (2:ℝ)^J) ∧
      levels F T lowerCount J ≤ ENNReal.ofReal
        (a * (1 + T + (totalD circle hard F 0 T).toReal) +
          b * Real.sqrt ((levels F T upperCount J).toReal * (totalD circle hard F 0 T).toReal))

end Matter
end

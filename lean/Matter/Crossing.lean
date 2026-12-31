-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free
public import Matter.Levels

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## Inputs from ordinary linear transport and from the earlier
paper on nonuniqueness. Neither estimate assumes global entropy. -/

def lineCeiling (J : ℤ) (v : V) : ℝ := (2:ℝ)^J / (1 + ‖v‖)^(9/2:ℝ)

def levelGas (F : Trajectory) (J : ℤ) : Trajectory :=
  fun t p => min (F t p) (lineCeiling J p.2)

def levelSource (F : Trajectory) (J : ℤ) : SpaceTime → ℝ :=
  fun z => if F z.1 z.2 ≤ lineCeiling (J+1) z.2.2 then Q hard (slice (F z.1) z.2.1) z.2.2 else 0

end Matter
end

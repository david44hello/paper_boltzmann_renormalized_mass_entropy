-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Entropy primitive with linear mass term restored. The cutoffs are
exp(-n) and exp(n). -/
def etaSlope (n : ℕ) (s : ℝ) : ℝ :=
  1 + Real.log (clip (Real.exp (-(n:ℝ))) (Real.exp n) s)

def etaPrim (n : ℕ) (r : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..r, etaSlope n s

def etaTest (n : ℕ) (r : ℝ) : ℝ := etaPrim n r - (1 + (n:ℝ)) * r

def cutH (Ω : Region) (n : ℕ) (g : State) : ℝ :=
  ∫ p, etaPrim n (g p) ∂phase Ω

def cutD (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ) (n : ℕ) : ℝ :=
  -(∫ u in Icc s t, ∫ p : Phase, Q B (slice (F u) p.1) p.2 *
    Real.log (clip (Real.exp (-(n:ℝ))) (Real.exp n) (F u p)) ∂phase Ω)

def CutBalance (Ω : Region) (B : Kernel) (F : Trajectory) (T : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ n : ℕ,
    cutH Ω n (F s) - cutH Ω n (F t) = cutD Ω B F s t n

def CollisionLimit (Ω : Region) (B : Kernel) (F : Trajectory) (T : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    Tendsto (fun n => (cutD Ω B F s t n : EReal)) atTop
      (𝓝 (totalD Ω B F s t : EReal))
end Matter
end

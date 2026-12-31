-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def PointEntropy : Prop :=
  ∀ g : Gas, (∀ᵐ v, 0 ≤ g v) → Integrable g → dissipation hard g ≠ ⊤ →
    Integrable (fun v => max 0 (logDensity g v))

/-- Large-density part of the argument in Lemma 9.1. -/
def LargeDensityEstimate : Prop :=
  ∀ g : Gas, (∀ᵐ v, 0 ≤ g v) → Integrable g → 0 < mass g →
    ∃ R c : ℝ, 1 ≤ R ∧ 0 < c ∧
      ENNReal.ofReal c * (∫⁻ v in {v | R ≤ g v}, ENNReal.ofReal (logDensity g v))
        ≤ dissipation hard g

def FiniteLocalEntropy (F : Trajectory) (T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space circle, finiteEntropy (slice (F t) x)

/-- The crossing estimate with entropy finite at almost every time and position
instead of globally finite at every time. It is proved in Proofs/LevelRate.lean
and Proofs/LevelTransport.lean from the named inputs of Theorem 1.11. -/
def LocalCrossing : Prop :=
  ∀ M E : ℝ, 0 ≤ M → 0 ≤ E → ∃ C : ℝ, 0 < C ∧ ∀ (F : Trajectory) (T : ℝ),
    0 ≤ T → Solution circle hard (Icc 0 T) F →
    (∀ t ∈ Icc 0 T, totalMass circle (F t) ≤ M) →
    (∀ t ∈ Icc 0 T, totalEnergy circle (F t) ≤ ENNReal.ofReal E) →
    totalD circle hard F 0 T ≠ ⊤ → FiniteLocalEntropy F T →
    number circle hard F 0 T ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal T + totalD circle hard F 0 T)

def SteadyCount : Prop :=
  ∀ F, Solution circle hard univ F → Steady F → totalEnergy circle (F 0) ≠ ⊤ →
    number circle hard F 0 1 ≠ ⊤
end Matter
end

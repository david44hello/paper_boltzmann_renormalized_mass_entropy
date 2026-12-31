-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## The small-ball and growth estimates in Section 2 -/

structure Window (χ : Gas) (r : ℝ) : Prop where
  regular : RadialTest χ
  range : ∀ v, χ v ∈ Icc 0 1
  inner : ∀ v, ‖v‖ ≤ r → χ v = 1
  outer : ∀ v, 2*r ≤ ‖v‖ → χ v = 0

def WindowBound (A : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (χ : ℝ → Gas), 0 ≤ C ∧ ∀ r ∈ Ioc 0 1, Window (χ r) r ∧
    ∀ v w, kernelTest A (χ r) v w ≤ C * (A r + r^2)

def annulusMass (μ : Measure V) (r : ℝ) : ℝ≥0∞ :=
  μ {v | v ≠ 0 ∧ ‖v‖ ≤ r}

def collisionFrequency (A : ℝ → ℝ) (μ : Measure V) : ℝ≥0∞ :=
  ∫⁻ v in ({0} : Set V)ᶜ, ENNReal.ofReal (A ‖v‖) ∂μ

def PersistentCost (A : ℝ → ℝ) (μ : ℝ → Measure V) : Prop :=
  ∀ s t κ : ℝ, 0 ≤ s → s < t → 0 < κ → (∀ x ∈ Icc s t, κ ≤ atom μ x) →
    (∫⁻ x in Icc s t, collisionFrequency A (μ x)) ≠ ⊤

def FastBand (μ : ℝ → Measure V) (T : ℝ) : Prop :=
  ∃ h H c : ℝ, 0 < h ∧ h < H ∧ 0 < c ∧ ∀ t ∈ Icc 0 T,
    ENNReal.ofReal c ≤ μ t {v : V | ‖v‖^2 ∈ Icc h H}

def GrowthTests (α : ℝ) : Prop :=
  ∃ (s t c K : ℝ) (Y : ℝ → ℝ≥0∞), s < t ∧ 0 < c ∧ 0 ≤ K ∧
    (∫⁻ x in Icc s t, Y x) ≠ ⊤ ∧
    ∀ δ : ℝ, 0 < δ → ∃ (r : ℝ) (u : ℝ → ℝ), 0 < r ∧ r < δ ∧ AbsolutelyContinuousOnInterval u s t ∧
      (∀ x ∈ Icc s t, 1 ≤ u x) ∧ u t ≤ 1 + K * r ^ (-3:ℝ) ∧
      ∀ᵐ x ∂volume.restrict (Icc s t), Y x ≠ ⊤ →
        (c * r ^ (-α) - (Y x).toReal) * u x ≤ deriv u x

/-- A duration of positive atom mass plus a thin slow shell leads to the
scaled growing tests in the proof of Proposition 2.5. The time derivative is only needed almost everywhere. -/
def GrowthStep (A : ℝ → ℝ) (α : ℝ) (μ : ℝ → Measure V) : Prop :=
  ∀ s t κ : ℝ, 0 ≤ s → s < t → 0 < κ → (∀ x ∈ Icc s t, κ ≤ atom μ x) →
    FastBand μ t → (∫⁻ x in Icc s t, collisionFrequency A (μ x)) ≠ ⊤ →
    (∀ δ : ℝ, 0 < δ → ∃ (r b : ℝ), 0 < r ∧ s < b ∧ b ≤ t ∧
      ∀ x ∈ Icc s b, annulusMass (μ x) r ≤ ENNReal.ofReal δ) → GrowthTests α
end Matter
end

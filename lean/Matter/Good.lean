-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def project (v : V) (σ : Direction) : ℝ := inner ℝ v σ.val / ‖v‖

def child (ε : ℝ) (v w : V) (σ : Direction) : V :=
  (2:ℝ)⁻¹ • (v+w+‖v-w‖ • (ε • σ.val))

def far (ε : ℝ) (v w : V) (σ : Direction) : Prop :=
  ‖v-w‖^2 ≤ 2 * ‖child ε v w σ - v‖^2

def goodAngles (ε : ℝ) : Set ℝ := {t | |t| ≤ 1 ∧ 1/2 ≤ ε*t}

def angleChange (ε t : ℝ) := ε*(1 - 2*t^2)

def angleMass (b : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2:ℝ) * ∫⁻ s in Ioo (-1:ℝ) 1, ENNReal.ofReal (b s)

def angleWeight (ε : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (goodAngles ε).indicator (fun u => ENNReal.ofReal (b (angleChange ε u))) t

def speedPower (γ : ℝ) (v w : V) : ℝ≥0∞ := ENNReal.ofReal (‖v-w‖ ^ γ)

def goodWeight (γ ε : ℝ) (b : ℝ → ℝ) (g : Gas) (v w : V) (σ : Direction) : ℝ≥0∞ :=
  ({z | far ε v z σ}).indicator (fun z =>
    ENNReal.ofReal (grad γ b v z σ) * ENNReal.ofReal (g v * g (child ε v z σ))) w

def changedWeight (γ ε : ℝ) (b : ℝ → ℝ) (g : Gas) (v u : V) (σ : Direction) : ℝ≥0∞ :=
  speedPower γ v u * ENNReal.ofReal (g v * g u) *
    angleWeight ε b (project (u-v) σ)

def GoodBound : Prop :=
  ∀ γ : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ → ℝ) (g : Gas), Measurable b →
    Measurable g → (∀ v, 0 ≤ g v) →
    observe (grad γ b) g (fun p => ENNReal.ofReal (crossTerm p)) ≤
      ENNReal.ofReal C * observe (grad γ b) g (fun p => ENNReal.ofReal (incoming p))

end Matter
end

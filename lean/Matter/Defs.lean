-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! # Renormalized solutions and collision observables -/

abbrev V := EuclideanSpace ℝ (Fin 3)

abbrev Gas := V → ℝ

abbrev Flow := ℝ → Gas

abbrev Direction := ↥(Metric.sphere (0 : V) 1)

abbrev Kernel := V → V → Direction → ℝ

def angular : Measure Direction :=
  let area := (volume : Measure V).toSphere
  (area univ)⁻¹ • area

def left (v w : V) (σ : Direction) : V := (2:ℝ)⁻¹ • (v + w + ‖v - w‖ • σ.val)

def right (v w : V) (σ : Direction) : V := (2:ℝ)⁻¹ • (v + w - ‖v - w‖ • σ.val)

def power (γ : ℝ) : Kernel := fun v w _ => ‖v - w‖ ^ γ

def osc (r : ℝ) : ℝ :=
  if r ≤ (Real.exp 1)⁻¹ then r ^ (-Real.sin (Real.log (Real.log (1/r)))) else 1

def oscillating : Kernel := fun v w _ => osc ‖v - w‖

def collision (B : Kernel) (g : Gas) (gain : Bool) (v : V) : ℝ≥0∞ :=
  ∫⁻ w : V, ∫⁻ σ : Direction, ENNReal.ofReal
    (B v w σ * if gain then g (left v w σ) * g (right v w σ) else g v * g w) ∂angular

def Q (B : Kernel) (g : Gas) (v : V) : ℝ :=
  (collision B g true v).toReal - (collision B g false v).toReal

/-- The two exceptional zero cases are handled before taking the logarithm. -/
def diss (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then ⊤
  else ENNReal.ofReal ((y - x) * Real.log (y / x))

def dissipation (B : Kernel) (g : Gas) : ℝ≥0∞ :=
  (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction, ENNReal.ofReal (B v w σ) *
    diss (g v * g w) (g (left v w σ) * g (right v w σ)) ∂angular) / 4

def mass (g : Gas) : ℝ := ∫ v, g v

def energy (g : Gas) : ℝ := ∫ v, ‖v‖ ^ 2 * g v

def kinetic (g : Gas) : Prop := Integrable (fun v => ‖v‖ ^ 2 * g v)

def radial (g : Gas) : Prop :=
  ∃ h : ℝ → ℝ, ∀ᵐ v : V, g v = h ‖v‖

def logDensity (g : Gas) (v : V) : ℝ := g v * Real.log (g v)

def finiteEntropy (g : Gas) : Prop := Integrable (logDensity g)

def entropyNorm (g : Gas) : ℝ := ∫ v, |logDensity g v|

/-- Only admissible renormalizations are tested. -/
def Allowed (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 β ∧ ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → (1+s) * |deriv β s| ≤ C

/-- The extended-valued rate must be finite almost everywhere before conversion. -/
def LocalRate {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) (S : Set X) (q : X → ℝ≥0∞) (g : X → ℝ) : Prop :=
  (∀ᵐ p ∂μ.restrict S, q p ≠ ⊤) ∧
  LocallyIntegrableOn (fun p => (q p).toReal / (1 + g p)) S μ

def HomTest (I : Set ℝ) (φ : ℝ × V → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ interior I ×ˢ (univ : Set V)

def HomEquation (B : Kernel) (I : Set ℝ) (f : Flow) : Prop :=
  ∀ β, Allowed β → ∀ φ, HomTest I φ →
    (∫ p : ℝ × V in I ×ˢ univ,
       β (f p.1 p.2) * deriv (fun s => φ (s, p.2)) p.1 +
       deriv β (f p.1 p.2) * Q B (f p.1) p.2 * φ p) = 0

/-- A density representative at each time. No moment or entropy assumption. -/
structure HomSolution (B : Kernel) (I : Set ℝ) (f : Flow) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry f) (volume.restrict (I ×ˢ univ))
  nonneg : ∀ t ∈ I, ∀ᵐ v, 0 ≤ f t v
  integrable : ∀ t ∈ I, Integrable (f t)
  continuous : ∀ t ∈ I, Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[I] t) (𝓝 0)
  rates : ∀ b, LocalRate volume (I ×ˢ univ)
    (fun p : ℝ × V => collision B (f p.1) b p.2) (Function.uncurry f)
  equation : HomEquation B I f

def Initial (g : Gas) : Prop :=
  (∀ᵐ v, 0 ≤ g v) ∧ radial g ∧ Integrable g ∧ 0 < mass g ∧ kinetic g

def Injection (J : ℝ → ℝ) : Prop :=
  ContinuousOn J (Ici 0) ∧ MonotoneOn J (Ici 0) ∧ J 0 = 0

def Creation (B : Kernel) (g : Gas) (J : ℝ → ℝ) (f : Flow) : Prop :=
  HomSolution B (Ici 0) f ∧ f 0 =ᵐ[volume] g ∧
  ∀ t ≥ 0, radial (f t) ∧ mass (f t) = mass g + J t ∧ kinetic (f t) ∧
    energy (f t) = energy g

def BoundedEntropy (f : Flow) : Prop :=
  ∃ C : ℝ, ∀ t ≥ 0, finiteEntropy (f t) ∧ entropyNorm (f t) ≤ C

def OscCreation : Prop :=
  ∀ (g : Gas) (J : ℝ → ℝ), Initial g → Injection J → ∃ f, Creation oscillating g J f

def Maxwell (a c : ℝ) (u v : V) : ℝ := a * Real.exp (-c * ‖v-u‖^2)

/-- Finiteness of the negative part makes the extended integral unambiguous. -/
def DefinedH {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → ℝ) : Prop :=
  Integrable (fun x => max 0 (-h x)) μ

/-- Used with DefinedH and measurable h. -/
def extendedH {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → ℝ) : EReal :=
  open Classical in
    if Integrable h μ then ((∫ x, h x ∂μ : ℝ) : EReal) else ⊤

def HFailure : Prop :=
  ∀ (g : Gas) (J : ℝ → ℝ) (f : Flow) (a c : ℝ),
    Initial g → 0 < c → (Real.exp 1)⁻¹ ≤ a → g =ᵐ[volume] Maxwell a c 0 →
    (Creation oscillating g J f ∨
      ∃ γ, -2 < γ ∧ γ < 0 ∧ Creation (power γ) g J f ∧ BoundedEntropy f) →
    ∀ t ≥ 0, 0 < J t →
      DefinedH volume (logDensity (f t)) ∧
      extendedH volume (logDensity g) < extendedH volume (logDensity (f t))

inductive Region where
  | box (d : ℕ)
  | whole

abbrev Phase := V × V

abbrev State := Phase → ℝ

abbrev Trajectory := ℝ → State

def valid : Region → Prop
  | .box d => 1 ≤ d ∧ d ≤ 3
  | .whole => True

def cube : Set V := {x | ∀ i : Fin 3, x i ∈ Ico (0:ℝ) 1}

def space : Region → Measure V
  | .box _ => volume.restrict cube
  | .whole => volume

def phase (Ω : Region) : Measure Phase := (space Ω).prod volume

def lifted (Ω : Region) (g : State) : Prop :=
  match Ω with
  | .whole => True
  | .box d => ∀ h : V, (∀ i : Fin 3, i.val < d → ∃ z : ℤ, h i = z) →
      ∀ᵐ p : Phase, g (p.1 + h, p.2) = g p

def slice (g : State) (x : V) : Gas := fun v => g (x,v)

def grad (γ : ℝ) (b : ℝ → ℝ) : Kernel :=
  fun v w σ => ‖v - w‖ ^ γ * b (inner ℝ (v-w) σ.val / ‖v-w‖)

def AngularCutoff (b : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc (-1) 1, 0 ≤ b s) ∧ IntegrableOn b (Icc (-1) 1) ∧
    0 < ∫ s in Icc (-1) 1, b s

def number (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc s t, ∫⁻ p : Phase, collision B (slice (F u) p.1) false p.2 ∂phase Ω

def totalD (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc s t, ∫⁻ x, dissipation B (slice (F u) x) ∂space Ω

def totalMass (Ω : Region) (g : State) : ℝ := ∫ p, g p ∂phase Ω

def totalEnergy (Ω : Region) (g : State) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (‖p.2‖^2 * g p) ∂phase Ω

def PositionMoment (Ω : Region) (g : State) : Prop :=
  Ω = .whole → Integrable (fun p : Phase => ‖p.1‖^2 * g p) (phase Ω)

def EBound (Ω : Region) (F : Trajectory) (I : Set ℝ) : Prop :=
  ∃ E : ℝ, ∀ t ∈ I, totalEnergy Ω (F t) ≤ ENNReal.ofReal E

def spatialLog (g : State) (p : Phase) : ℝ := g p * Real.log (g p)

def H (Ω : Region) (g : State) := extendedH (phase Ω) (spatialLog g)

def Admissible (Ω : Region) (g : State) : Prop :=
  Integrable g (phase Ω) ∧ totalEnergy Ω g ≠ ⊤ ∧
    Integrable (spatialLog g) (phase Ω) ∧ PositionMoment Ω g

def KineticTest (I : Set ℝ) (φ : ℝ × Phase → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ interior I ×ˢ (univ : Set Phase)

def along (φ : ℝ × Phase → ℝ) (z : ℝ × Phase) : ℝ :=
  deriv (fun h : ℝ => φ (z.1+h, z.2.1 + h • z.2.2, z.2.2)) 0

structure Solution (Ω : Region) (B : Kernel) (I : Set ℝ) (F : Trajectory) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry F) (volume.restrict (I ×ˢ univ))
  periodicLift : ∀ t ∈ I, lifted Ω (F t)
  nonneg : ∀ t ∈ I, ∀ᵐ p : Phase, 0 ≤ F t p
  integrable : ∀ t ∈ I, Integrable (F t) (phase Ω)
  continuous : ∀ t ∈ I,
    Tendsto (fun s => ∫ p, |F s p - F t p| ∂phase Ω) (𝓝[I] t) (𝓝 0)
  rates : ∀ b, LocalRate volume (I ×ˢ univ)
    (fun z : ℝ × Phase => collision B (slice (F z.1) z.2.1) b z.2.2) (Function.uncurry F)
  equation : ∀ β, Allowed β → ∀ φ, KineticTest I φ →
    (∫ z : ℝ × Phase in I ×ˢ univ, β (F z.1 z.2) * along φ z +
      deriv β (F z.1 z.2) * Q B (slice (F z.1) z.2.1) z.2.2 * φ z) = 0

def HIdentity (Ω : Region) (B : Kernel) (F : Trajectory) (T : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    H Ω (F t) + (totalD Ω B F s t : EReal) = H Ω (F s)

def EntropyTheorem : Prop :=
  ∀ (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (T : ℝ),
    valid Ω → AngularCutoff b → 0 ≤ T → Solution Ω (grad γ b) (Icc 0 T) F →
    EBound Ω F (Icc 0 T) → number Ω (grad γ b) F 0 T ≠ ⊤ → PositionMoment Ω (F 0) →
      (∀ t ∈ Icc 0 T, totalMass Ω (F t) = totalMass Ω (F 0)) ∧
      (∀ t ∈ Icc 0 T, DefinedH (phase Ω) (spatialLog (F t))) ∧
      HIdentity Ω (grad γ b) F T ∧
      (Admissible Ω (F 0) → (∀ t ∈ Icc 0 T, Admissible Ω (F t)) ∧
        totalD Ω (grad γ b) F 0 T ≠ ⊤)

def Steady (F : Trajectory) : Prop := ∀ t, F t =ᵐ[volume] F 0

def Repeats (F : Trajectory) (P : ℝ) : Prop := ∀ t, F (t+P) =ᵐ[volume] F t

def Equilibrium (Ω : Region) (F : Trajectory) : Prop :=
  (∀ t, F t =ᵐ[volume] (fun _ => 0)) ∨
    (Ω ≠ .whole ∧ ∃ (a c : ℝ) (u : V), 0 < a ∧ 0 < c ∧
      ∀ t, F t =ᵐ[volume] fun p => Maxwell a c u p.2)

def PeriodicTheorem : Prop :=
  ∀ (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (P : ℝ),
    valid Ω → AngularCutoff b → Solution Ω (grad γ b) univ F → EBound Ω F univ →
    0 < P → Repeats F P → number Ω (grad γ b) F 0 P ≠ ⊤ → Equilibrium Ω F

def hard : Kernel := grad 1 (fun _ => 1)

def circle := Region.box 1

def OneVariable : Prop :=
  ∀ F, Solution circle hard univ F → Steady F → totalEnergy circle (F 0) ≠ ⊤ →
    number circle hard F 0 1 ≠ ⊤ ∧ Equilibrium circle F

def CubicDensity : Prop :=
  ∀ (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory),
    valid (.box d) → 0 ≤ γ → γ ≤ 1 → AngularCutoff b →
    Solution (.box d) (grad γ b) univ F → Steady F → totalEnergy (.box d) (F 0) ≠ ⊤ →
    MemLp (fun x => mass (slice (F 0) x)) 3 (space (.box d)) → Equilibrium (.box d) F

def RateTheorem : Prop :=
  ∀ M E : ℝ, 0 ≤ M → 0 ≤ E → ∃ C : ℝ, 0 < C ∧ ∀ (F : Trajectory) (T : ℝ),
    0 ≤ T → Solution circle hard (Icc 0 T) F →
    (∀ t ∈ Icc 0 T, totalMass circle (F t) ≤ M) →
    (∀ t ∈ Icc 0 T, totalEnergy circle (F t) ≤ ENNReal.ofReal E) →
    number circle hard F 0 T ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal T + totalD circle hard F 0 T)

def HInequality (F : Trajectory) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, H circle (F t) + (totalD circle hard F 0 t : EReal) ≤ H circle (F 0)

def Equivalence : Prop :=
  ∀ (F : Trajectory) (T : ℝ), 0 ≤ T → Solution circle hard (Icc 0 T) F →
    EBound circle F (Icc 0 T) → Admissible circle (F 0) →
    (HInequality F T ↔ totalD circle hard F 0 T ≠ ⊤) ∧
    (totalD circle hard F 0 T ≠ ⊤ ↔ number circle hard F 0 T ≠ ⊤) ∧
    (number circle hard F 0 T ≠ ⊤ ↔ HIdentity circle hard F T)

abbrev SpaceTime := ℝ × Phase

def trav (t : ℝ) (p : Phase) : Phase := (p.1 + t • p.2, p.2)

/-- Distributional transport with locally integrable source, in the
straight-line form used in Section 9.4 of the nonuniqueness paper. -/
def LinearTraces : Prop :=
  ∀ (T : ℝ) (h q : SpaceTime → ℝ), 0 ≤ T →
    LocallyIntegrableOn h (Icc 0 T ×ˢ univ) volume →
    LocallyIntegrableOn q (Icc 0 T ×ˢ univ) volume →
    (∀ φ, KineticTest (Icc 0 T) φ →
      (∫ z in Icc 0 T ×ˢ univ, h z * along φ z + q z * φ z) = 0) →
    ∀ᵐ p : Phase, ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), l t = h (t, trav t p) ∧
        HasDerivAt l (q (t, trav t p)) t

def longitudinal (g : Gas) : ℝ≥0∞ :=
  ∫⁻ v : V, ∫⁻ w : V, ENNReal.ofReal (|v 0 - w 0| * (g v * g w))

def rateTotal (q : SpaceTime → ℝ) (T : ℝ) :=
  ∫⁻ t in Icc 0 T, ∫⁻ x, ∫⁻ v, ENNReal.ofReal |q (t,x,v)| ∂volume ∂space circle

/-- Lemma 9.1 of the nonuniqueness paper, with the first coordinate
moment bounded by mass plus energy. q is an upper bound for the
derivative in absolute value, evaluated on the same lifted lines. -/
def BonyCount : Prop :=
  ∀ M E : ℝ, 0 ≤ M → 0 ≤ E → ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 0 ≤ T →
    ∀ (H : Trajectory) (q : SpaceTime → ℝ),
    AEStronglyMeasurable (Function.uncurry H) (volume.restrict (Icc 0 T ×ˢ univ)) →
    AEMeasurable q (volume.restrict (Icc 0 T ×ˢ univ)) →
    (∀ t ∈ Icc 0 T, lifted circle (H t)) →
    (∀ t ∈ Icc 0 T, ∀ᵐ p, 0 ≤ H t p) →
    (∀ t ∈ Icc 0 T, Integrable (H t) (phase circle)) →
    (∀ t ∈ Icc 0 T, totalMass circle (H t) ≤ M) →
    (∀ t ∈ Icc 0 T, totalEnergy circle (H t) ≤ ENNReal.ofReal E) →
    (∀ᵐ p : Phase, ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), l t = H t (trav t p) ∧
        |deriv l t| ≤ |q (t, trav t p)|) →
    (∫⁻ t in Icc 0 T, ∫⁻ x, longitudinal (slice (H t) x) ∂space circle) ≤
      ENNReal.ofReal A * (1 + ENNReal.ofReal T + rateTotal q T)

def below (J : ℤ) (g : Gas) (v : V) : Prop :=
  (1 + ‖v‖) ^ (9/2:ℝ) * g v ≤ (2:ℝ)^J

open Classical in
def lowerCount (g : Gas) (J : ℤ) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ w, if below J g v ∧ below J g w then
    ENNReal.ofReal (|v 0 - w 0| * (g v * g w)) else 0

open Classical in
def upperCount (g : Gas) (J : ℤ) : ℝ≥0∞ :=
  ∫⁻ v, if below (J+1) g v then collision hard g false v else 0

def fullCount (g : Gas) : ℝ≥0∞ := ∫⁻ v, collision hard g false v

/-- Pointwise input from Lemma 9.2 of the nonuniqueness paper.
R is the mass squared times the scale radius at a good point,
zero at a bad or vacant point. The positive level b is immaterial
in the latter cases. A single larger constant suffices. -/
def PointLevels : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ g : Gas,
    (∀ᵐ v, 0 ≤ g v) → Integrable g → kinetic g → finiteEntropy g →
    dissipation hard g ≠ ⊤ →
    ∃ (R : ℝ≥0∞) (b : ℝ), 0 < b ∧
      fullCount g ≤ ENNReal.ofReal c * dissipation hard g + ENNReal.ofReal c * R ∧
      (∀ J : ℤ, b ≤ (2:ℝ)^(J-k) → R ≤ ENNReal.ofReal c * lowerCount g J) ∧
      ∀ J : ℤ, (2:ℝ)^J ≤ b → upperCount g J ≤
        ENNReal.ofReal c * dissipation hard g + ENNReal.ofReal c *
          (ENNReal.ofReal (((2:ℝ)^J/b)^(11/20:ℝ)) * R)

/-! ## Auxiliary definitions for the proofs -/

def law (g : Gas) : Measure V := volume.withDensity (fun v => ENNReal.ofReal (g v))

def Isotropic (μ : Measure V) : Prop :=
  ∀ R : V ≃ₗᵢ[ℝ] V, Measure.map R μ = μ

def RadialTest (φ : Gas) : Prop :=
  (∀ v w, ‖v‖ = ‖w‖ → φ v = φ w) ∧ ContDiff ℝ 2 φ ∧
    ∃ C : ℝ, ∀ v, |φ v| ≤ C ∧ ‖iteratedFDeriv ℝ 2 φ v‖ ≤ C

def kernelTest (A : ℝ → ℝ) (φ : Gas) (v w : V) : ℝ :=
  if v = w then 0 else A ‖v-w‖ *
    ((∫ σ : Direction, φ (left v w σ) + φ (right v w σ) ∂angular) - φ v - φ w)

def weakRate (A : ℝ → ℝ) (φ : Gas) (μ : Measure V) : ℝ :=
  ∫ v, ∫ w, kernelTest A φ v w ∂μ ∂μ

def SourceBalance (A : ℝ → ℝ) (g : Gas) (J : ℝ → ℝ) (μ : ℝ → Measure V) : Prop :=
  ∀ φ, RadialTest φ → ∀ t ≥ 0,
    IntegrableOn (fun s => weakRate A φ (μ s)) (Icc 0 t) ∧
    (∫ v, φ v ∂μ t) = (∫ v, φ v * g v) + φ 0 * J t +
      (1/2:ℝ) * ∫ s in Icc 0 t, weakRate A φ (μ s)

def AtRest (A : ℝ → ℝ) (g : Gas) (J : ℝ → ℝ) (f : Flow) : Prop :=
  SourceBalance A g J (fun t => law (f t))

structure WeakSource (A : ℝ → ℝ) (g : Gas) (J : ℝ → ℝ) (μ : ℝ → Measure V) : Prop where
  initial : μ 0 = law g
  finite : ∀ t ≥ 0, μ t univ ≠ ⊤
  radial : ∀ t ≥ 0, Isotropic (μ t)
  continuous : ∀ φ : V → ℝ, Continuous φ → (∃ C : ℝ, ∀ v, |φ v| ≤ C) →
    ContinuousOn (fun t => ∫ v, φ v ∂μ t) (Ici 0)
  energy_eq : ∀ t ≥ 0,
    (∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂μ t) = ENNReal.ofReal (energy g)
  tails : ∀ T ≥ 0, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 T,
    (∫⁻ v in {v : V | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ ^ 2) ∂μ t) < ENNReal.ofReal ε
  balance : SourceBalance A g J μ

def atom (μ : ℝ → Measure V) (t : ℝ) : ℝ := (μ t).real {0}

structure OscHyp (A : ℝ → ℝ) (a α : ℝ) : Prop where
  exponent : 0 < a ∧ a < 2
  band : 0 < α ∧ α < 1
  continuous : ContinuousOn A (Ioi 0)
  positive : ∀ r > 0, 0 < A r
  bounded : ∃ C, ∀ r ≥ 1, A r ≤ C
  lower : MonotoneOn (fun r : ℝ => r ^ a * A r) (Ioc 0 1)
  upper : AntitoneOn (fun r : ℝ => r ^ (-a) * A r) (Ioc 0 1)
  troughs : ∀ δ : ℝ, 0 < δ → ∃ r, 0 < r ∧ r < δ ∧ A r < δ
  bands : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ ∧ ρ < 1 ∧
    ∀ r ∈ Icc (ρ^4) ρ, ρ ^ (-α) ≤ A r

end Matter
end

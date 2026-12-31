-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxWeight
public import Matter.Proofs.Sphere
public import Matter.Proofs.MaxwellBal

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

abbrev Triple := Phase × Direction

def trials (μ : Measure V) : Measure Triple := (μ.prod μ).prod angular

def v₁ (x : Triple) : V := x.1.1
def v₂ (x : Triple) : V := x.1.2
def v₃ (x : Triple) : V := left x.1.1 x.1.2 x.2
def v₄ (x : Triple) : V := right x.1.1 x.1.2 x.2

@[fun_prop] theorem meas₁ : Measurable v₁ := measurable_fst.fst
@[fun_prop] theorem meas₂ : Measurable v₂ := measurable_fst.snd
@[fun_prop] theorem meas₃ : Measurable v₃ := by unfold v₃ left; fun_prop
@[fun_prop] theorem meas₄ : Measurable v₄ := by unfold v₄ right; fun_prop

def speed (x : Triple) : ℝ := ‖v₁ x - v₂ x‖
def inc (m : ℝ) (p : ℝ → ℝ) (x : Triple) : ℝ := (m⁻¹ - p (speed x))/2
def out (p : ℝ → ℝ) (x : Triple) : ℝ := p (speed x)/2

structure Permit (m : ℝ) (p : ℝ → ℝ) : Prop where
  pos : 0 < m
  hm : Measurable p
  bound : ∀ z, 0 ≤ p z ∧ p z ≤ m⁻¹

theorem coeffs {m : ℝ} {p : ℝ → ℝ} (h : Permit m p) :
    Coeff (inc m p) ∧ Coeff (out p) := by
  have hm : Measurable speed := (meas₁.sub meas₂).norm
  refine ⟨⟨((measurable_const.sub (h.hm.comp hm)).div_const _), fun x =>
    div_nonneg (sub_nonneg.mpr (h.bound _).2) (by norm_num), m⁻¹/2, fun x => ?_⟩,
    ⟨(h.hm.comp hm).div_const _, fun _ => div_nonneg (h.bound _).1 (by norm_num), m⁻¹/2,
      fun x => div_le_div_of_nonneg_right (h.bound _).2 (by norm_num)⟩⟩
  exact div_le_div_of_nonneg_right (sub_le_self _ (h.bound _).1) (by norm_num)

def step (μ : Measure V) (p : ℝ → ℝ) (j : ℝ) : Measure V :=
  let ν := trials μ
  let a := inc (μ.real univ) p
  (part ν a v₁ + part ν a v₂) + (part ν (out p) v₃ + part ν (out p) v₄) +
    ENNReal.ofReal j • Measure.dirac 0

def spin (R : V ≃ₗᵢ[ℝ] V) (ω : Direction) : Direction := ⟨R ω.1, by simp⟩
def turn (R : V ≃ₗᵢ[ℝ] V) : Triple → Triple := Prod.map (Prod.map R R) (spin R)

theorem turn_preserving {μ : Measure V} [IsFiniteMeasure μ]
    (h : Isotropic μ) (R : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (turn R) (trials μ) (trials μ) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hR := R.continuous.measurable
  have hs : MeasurePreserving (spin R) Exchange.sphereArea Exchange.sphereArea :=
    Exchange.sphereArea_isometry_invariant R
  have ha : angular.map (spin R) = angular := by
    change Measure.map _ ((Exchange.sphereArea univ)⁻¹ • Exchange.sphereArea) = _
    rw [Measure.map_smul _ hs.measurable.aemeasurable, hs.map_eq]
    rfl
  have hp : Measurable (Prod.map R R) := by fun_prop
  refine ⟨hp.prodMap hs.measurable, ?_⟩
  unfold turn trials
  rw [← Measure.map_prod_map _ _ hp hs.measurable, ← Measure.map_prod_map _ _ hR hR, ha, h R]

theorem step_iso {μ : Measure V} [IsFiniteMeasure μ] {p : ℝ → ℝ}
    (hm : Isotropic μ) (hp : Permit (μ.real univ) p) (j : ℝ) :
    Isotropic (step μ p j) := by
  intro R
  have ht := turn_preserving hm R
  have hdist (x : Triple) : speed (turn R x) = speed x := by
    change ‖R x.1.1 - R x.1.2‖ = ‖x.1.1-x.1.2‖
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have ha (x : Triple) : inc (μ.real univ) p (turn R x) = inc (μ.real univ) p x :=
    by rw [inc, hdist]; rfl
  have hb (x : Triple) : out p (turn R x) = out p x := by rw [out, hdist]; rfl
  have hl (x : Triple) : v₃ (turn R x) = R (v₃ x) := by
    simp only [v₃, left, turn, Prod.map, spin, map_smul, map_add, ← map_sub,
      LinearIsometryEquiv.norm_map]
  have hr (x : Triple) : v₄ (turn R x) = R (v₄ x) := by
    simp only [v₄, right, turn, Prod.map, spin, map_smul, map_add, map_sub,
      show ‖R x.1.1 - R x.1.2‖ = ‖x.1.1 - x.1.2‖ from hdist x]
  obtain ⟨hi,ho⟩ := coeffs hp
  simp only [step,Measure.map_add _ _ R.continuous.measurable,
    part_iso ht hi.meas meas₁ R ha (fun _ => rfl),part_iso ht hi.meas meas₂ R ha (fun _ => rfl),
    part_iso ht ho.meas meas₃ R hb hl,part_iso ht ho.meas meas₄ R hb hr,
    Measure.map_smul _ R.continuous.measurable.aemeasurable, Measure.map_dirac' R.continuous.measurable, map_zero]

end Approx

end Matter
end

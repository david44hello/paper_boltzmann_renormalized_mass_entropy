-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxStep
public import Matter.Proofs.ApproxInitial
public import Matter.Proofs.OscCap

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

open Complex

theorem sphere_spin (R : V ≃ₗᵢ[ℝ] V) : angular.map (spin R) = angular := by
  have hs : MeasurePreserving (spin R) Exchange.sphereArea Exchange.sphereArea :=
    Exchange.sphereArea_isometry_invariant R
  change Measure.map _ ((Exchange.sphereArea univ)⁻¹ • Exchange.sphereArea) = _
  rw [Measure.map_smul _ hs.measurable.aemeasurable, hs.map_eq]
  rfl

theorem rotation {v w : V} (h : ‖v‖ = ‖w‖) : ∃ R : V ≃ₗᵢ[ℝ] V, R v = w :=
  ⟨_,Submodule.reflection_sub h⟩

def test (x w : V) : ℂ := Complex.exp ((inner ℝ x w : ℂ)*I)

@[fun_prop] theorem test_cont : Continuous (Function.uncurry test) := by
  unfold Function.uncurry test
  fun_prop

theorem test_rot (R : V ≃ₗᵢ[ℝ] V) (x w : V) : test (R x) (R w) = test x w := by
  rw [test,R.inner_map_map];rfl

theorem char_iso {μ : Measure V} (h : Isotropic μ) {v w : V} (he : ‖v‖ = ‖w‖) :
    charFun μ v = charFun μ w := by
  obtain ⟨R,rfl⟩ := rotation he
  have hm : Measurable (fun x => test x (R v)) := by unfold test; fun_prop
  have ht := integral_map (μ := μ) R.continuous.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h R] at ht
  change (∫ x, test x (R v) ∂μ) = ∫ x, test (R x) (R v) ∂μ at ht
  simp_rw [test_rot] at ht
  exact ht.symm

def profile (w : V) (z : ℝ) :=
  ∫ σ : Direction, test (Real.sqrt z • Exchange.stdBasis 0) (‖w‖ • σ.val) ∂angular

theorem avg_test (v w : V) :
    (∫ σ : Direction, test v (‖w‖ • σ.val) ∂angular) = profile w (e v) := by
  have he : ‖Real.sqrt (e v) • Exchange.stdBasis 0‖ = ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Exchange.stdBasis_norm,
      mul_one,e,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨R,hR⟩ := rotation he
  have ht : Measurable (spin R) := (Exchange.sphereArea_isometry_invariant R).measurable
  have hm : Measurable (fun σ : Direction => test v (‖w‖ • σ.val)) := by unfold test; fun_prop
  rw [← sphere_spin R, integral_map ht.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  change test v (‖w‖ • R σ.val) = _
  rw [← map_smul]
  conv_lhs => rw [← hR, test_rot]

theorem char_profile {μ : Measure V} [IsFiniteMeasure μ] (h : Isotropic μ) (w : V) :
    charFun μ w = ∫ z, profile w z ∂μ.map e := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hm : StronglyMeasurable (Function.uncurry
      (fun z σ => test (Real.sqrt z • Exchange.stdBasis 0) (‖w‖ • (σ : Direction).val))) := by
    apply Continuous.stronglyMeasurable
    unfold Function.uncurry test
    fun_prop
  have hp : StronglyMeasurable (profile w) := hm.integral_prod_right'
  have hi : Integrable (Function.uncurry (fun v (σ : Direction) =>
      test v (‖w‖ • σ.val))) (μ.prod angular) := by
    have hc : Continuous (fun p : V × Direction => test p.1 (‖w‖ • p.2.val)) := by
      unfold test; fun_prop
    apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    exact ae_of_all _ fun p => by simp [test]
  rw [integral_map e_cont.measurable.aemeasurable hp.aestronglyMeasurable]
  simp_rw [← avg_test]
  rw [integral_integral_swap hi]
  have he (σ : Direction) : (∫ v, test v (‖w‖ • σ.val) ∂μ) = charFun μ w := by
    apply char_iso h
    rw [norm_smul, Real.norm_eq_abs,abs_norm,sphere_radius,mul_one]
  simp_rw [he]
  simp

theorem iso_ext {μ ν : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Isotropic μ) (hn : Isotropic ν) (he : μ.map e = ν.map e) : μ = ν := by
  apply Measure.ext_of_charFun
  funext w
  rw [char_profile hm,char_profile hn,he]

end Recover

end Matter
end

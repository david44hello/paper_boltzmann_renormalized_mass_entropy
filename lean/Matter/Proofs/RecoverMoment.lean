-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverLeg
public import Matter.Proofs.ApproxKernel

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

def moment (ν : Measure V) := (ν.withDensity (fun v => ENNReal.ofReal (e v))).map e

theorem moment_finite {ν : Measure V} (hi : Integrable e ν) : IsFiniteMeasure (moment ν) := by
  let : IsFiniteMeasure (ν.withDensity (fun v => ENNReal.ofReal (e v))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ e_nn)]
    finiteness
  unfold moment
  infer_instance

theorem moment_int (ν : Measure V) {f : ℝ → ℝ} (hf : ScaleTest f) :
    (∫ z, f z ∂moment ν) = ∫ v, weigh f v ∂ν := by
  rw [moment, integral_map e_cont.measurable.aemeasurable hf.meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul e_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (e_nn _),smul_eq_mul,weigh]

def input (κ : Model) (ν : Measure V) (D : Measure Triple) :=
  (moment ν + moment ν) + (leg κ D v₁ + leg κ D v₂)
def output (κ : Model) (ν : Measure V) (D : Measure Triple) :=
  (moment ν + moment ν) + (leg κ D v₃ + leg κ D v₄)

variable {f : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}

def integrand (κ : Model) (φ : Gas) (x : Triple) := κ.A (speed x) * diff φ x

theorem kernel_mean (κ : Model) {φ : Gas} {C : ℝ} (h : Probe φ C) (v w : V) :
    kernelTest κ.A φ v w = ∫ σ, integrand κ φ ((v,w),σ) ∂angular := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have he : (fun σ => integrand κ φ ((v,w),σ)) = fun σ => κ.A ‖v-w‖ *
      (φ (left v w σ) + φ (right v w σ) - φ v - φ w) := rfl
  rw [he,integral_const_mul]
  by_cases hv : v = w
  · simp [kernelTest,hv,left,right, ← two_smul ℝ, smul_smul]
    <;> norm_num
    right; ring
  obtain ⟨M,hM⟩ := h.bounded
  have hc := h.cont.measurable
  have h1 : Integrable (fun σ => φ (left v w σ)) angular :=
    int_bdd (hc.comp (show Measurable (left v w) by unfold left; fun_prop)) (fun _ => hM _)
  have h2 : Integrable (fun σ => φ (right v w σ)) angular :=
    int_bdd (hc.comp (show Measurable (right v w) by unfold right; fun_prop)) (fun _ => hM _)
  have hi : Integrable (fun σ => φ (left v w σ) + φ (right v w σ)) angular := h1.add h2
  have hi' : Integrable (fun σ => φ (left v w σ) + φ (right v w σ) - φ v) angular :=
    hi.sub (integrable_const _)
  rw [kernelTest,ite_eq_right hv,integral_sub hi' (integrable_const _),
      integral_sub hi (integrable_const _), integral_const, integral_const, probReal_univ,
      one_smul,one_smul]

theorem rate_eq (h : Family κ g J μ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ScaleTest f) (hw : RadialTest (weigh f)) :
    weakRate κ.A (weigh f) (μ t) =
      ((∫ x, pay κ v₃ f x ∂trials (μ t)) + ∫ x, pay κ v₄ f x ∂trials (μ t)) -
      ((∫ x, pay κ v₁ f x ∂trials (μ t)) + ∫ x, pay κ v₂ f x ∂trials (μ t)) := by
  let : IsFiniteMeasure (μ t) := h.fin ht
  obtain ⟨C,hp⟩ := from_radial hw
  have he (x : Triple) : integrand κ (weigh f) x = (pay κ v₃ f x + pay κ v₄ f x) -
      (pay κ v₁ f x + pay κ v₂ f x) := by
    unfold integrand diff pay speed factor
    by_cases hh : v₁ x - v₂ x = 0
    · have hz := hp.quad x
      simp only [speed,hh,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,abs_nonpos_iff] at hz
      unfold diff at hz
      simp only [hh,coeff,ite_true,mul_zero,add_zero,sub_zero,hz]
    rw [κ.off hh]
    ring
  have i₁ := pay_int h ht role₁ hf
  have i₂ := pay_int h ht role₂ hf
  have i₃ := pay_int h ht role₃ hf
  have i₄ := pay_int h ht role₄ hf
  have ia : Integrable (fun x => pay κ v₃ f x + pay κ v₄ f x) (trials (μ t)) := i₃.add i₄
  have ib : Integrable (fun x => pay κ v₁ f x + pay κ v₂ f x) (trials (μ t)) := i₁.add i₂
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hi : Integrable (integrand κ (weigh f)) (trials (μ t)) :=
    (ia.sub ib).congr (ae_of_all _ fun x => (he x).symm)
  have hi' : Integrable (fun p : Phase => ∫ σ, integrand κ (weigh f) (p,σ) ∂angular)
      ((μ t).prod (μ t)) := hi.integral_prod_left
  have hweak : weakRate κ.A (weigh f) (μ t) =
      ∫ x, integrand κ (weigh f) x ∂trials (μ t) := by
    unfold weakRate
    simp_rw [kernel_mean κ hp]
    rw [trials,integral_prod _ hi,integral_prod _ hi']
  rw [hweak]
  simp_rw [he]
  rw [integral_sub ia ib,integral_add i₃ i₄,integral_add i₁ i₂]

end Recover

end Matter
end

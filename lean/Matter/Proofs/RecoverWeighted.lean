-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverModel
public import Matter.Proofs.ApproxRate
public import Matter.Proofs.ApproxInitial

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {μ : Measure V} [IsFiniteMeasure μ] [NullSingletonClass μ]

theorem avg_cost (κ : Model) (h : Isotropic μ) (w : V) :
    (∫⁻ v, ENNReal.ofReal (e w * coeff κ.A (v-w)) ∂μ) ≤
      ENNReal.ofReal (κ.c*(1+e w)) * μ univ := by
  by_cases hw : w = 0
  · simp [hw]
  have hp := norm_pos_iff.mpr hw
  have he : e w * (κ.c * major ‖w‖) = κ.c*(1+e w) := by
    unfold major e
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    field_simp
    <;> ring
  simp_rw [ENNReal.ofReal_mul (e_nn w)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_of_nonneg_left (κ.rotate h hw) (by positivity)).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul (e_nn _),he]

def factor (κ : Model) (x : Triple) := coeff κ.A (v₁ x - v₂ x)
theorem factor_meas (κ : Model) : Measurable (factor κ) := κ.meas.comp (meas₁.sub meas₂)
theorem factor_nn (κ : Model) (x : Triple) : 0 ≤ factor κ x := κ.nn _

def cost (κ : Model) (μ : Measure V) (q : Triple → V) :=
  ∫⁻ x, ENNReal.ofReal (e (q x) * factor κ x) ∂trials μ

theorem both_costs (κ : Model) (hm : Isotropic μ) (hi : Integrable e μ) :
    let bound := ENNReal.ofReal (κ.c*(μ.real univ + ∫ v, e v ∂μ)) * μ univ
    cost κ μ v₁ ≤ bound ∧ cost κ μ v₂ ≤ bound := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hi' : Integrable (fun w => κ.c*(1+e w)) μ :=
    ((integrable_const (1:ℝ)).add hi).const_mul _
  have he : (∫⁻ w, ENNReal.ofReal (κ.c*(1+e w)) * μ univ ∂μ) =
      ENNReal.ofReal (κ.c*(μ.real univ + ∫ v, e v ∂μ)) * μ univ := by
    rw [lintegral_mul_const' _ _ (measure_ne_top μ univ),
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun w =>
        mul_nonneg κ.pos.le (add_nonneg zero_le_one (e_nn _))),
      integral_const_mul,integral_add (integrable_const _) hi,integral_const,smul_eq_mul,mul_one]
  have hb := (lintegral_mono (μ := μ) (avg_cost κ hm)).trans_eq he
  have h1 : Measurable (fun x : Triple => ENNReal.ofReal (e (v₁ x)*factor κ x)) :=
    ((e_cont.measurable.comp meas₁).mul (factor_meas κ)).ennreal_ofReal
  have h2 : Measurable (fun x : Triple => ENNReal.ofReal (e (v₂ x)*factor κ x)) :=
    ((e_cont.measurable.comp meas₂).mul (factor_meas κ)).ennreal_ofReal
  have hsym (v w : V) : coeff κ.A (v-w) = coeff κ.A (w-v) := by
    by_cases h : v = w
    · rw [h]
    rw [κ.off (sub_ne_zero.mpr h),κ.off (sub_ne_zero.mpr (Ne.symm h)),norm_sub_rev]
  have hg : Measurable (fun p : Phase => ENNReal.ofReal (e p.1 * coeff κ.A (p.2-p.1))) :=
    ((e_cont.measurable.comp measurable_fst).mul
      (κ.meas.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal
  have hsw := lintegral_lintegral_swap (μ := μ) (ν := μ)
    (f := fun v w => ENNReal.ofReal (e v * coeff κ.A (w-v))) hg.aemeasurable
  dsimp only
  unfold cost trials
  rw [lintegral_prod _ h1.aemeasurable,lintegral_prod _ h2.aemeasurable]
  simp only [v₁,v₂,factor,lintegral_const,measure_univ,mul_one]
  constructor
  · have hg' : Measurable (fun p : Phase => ENNReal.ofReal (e p.1 * coeff κ.A (p.1-p.2))) :=
      ((e_cont.measurable.comp measurable_fst).mul
        (κ.meas.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
    rw [lintegral_prod _ hg'.aemeasurable]
    exact le_trans (lintegral_mono fun v => lintegral_mono fun w =>
      le_of_eq (congrArg (fun x => ENNReal.ofReal (e v * x)) (hsym v w))) hb
  · have hg' : Measurable (fun p : Phase => ENNReal.ofReal (e p.2 * coeff κ.A (p.1-p.2))) :=
      ((e_cont.measurable.comp measurable_snd).mul
        (κ.meas.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal
    rw [lintegral_prod _ hg'.aemeasurable, ← hsw]
    exact hb

end Recover

end Matter
end

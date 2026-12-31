-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {X : Type*} [MeasurableSpace X]

def part (ν : Measure X) (a : X → ℝ) (p : X → V) : Measure V :=
  (ν.withDensity (fun x => ENNReal.ofReal (a x))).map p

structure Coeff (a : X → ℝ) : Prop where
  meas : Measurable a
  nn : ∀ x, 0 ≤ a x
  bound : ∃ C, ∀ x, a x ≤ C

theorem part_eval {ν : Measure X} {a : X → ℝ} {p : X → V} {φ : Gas}
    (ha : Coeff a) (hp : Measurable p) (hf : Measurable φ) (hi : Integrable (φ ∘ p) ν) :
    Integrable φ (part ν a p) ∧
    Integrable (fun x => a x * φ (p x)) ν ∧
    (∫ v, φ v ∂part ν a p) = ∫ x, a x * φ (p x) ∂ν := by
  obtain ⟨C,hC⟩ := ha.bound
  have h := hi.bdd_mul ha.meas.aestronglyMeasurable (c := C) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ha.nn x)]; exact hC x)
  have htop : ∀ᵐ x ∂ν, ENNReal.ofReal (a x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold part
  refine ⟨?_,h,?_⟩
  · rw [integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable,
      integrable_withDensity_iff_integrable_smul' ha.meas.ennreal_ofReal htop]
    simpa only [ENNReal.toReal_ofReal (ha.nn _), smul_eq_mul] using h
  · rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul ha.meas.ennreal_ofReal htop]
    simp only [ENNReal.toReal_ofReal (ha.nn _), smul_eq_mul]

theorem invariant_density {ν : Measure X} {a : X → ℝ≥0∞} {T : X → X}
    (ht : MeasurePreserving T ν ν) (ha : AEMeasurable a ν)
    (he : ∀ᵐ x ∂ν, a (T x) = a x) :
    (ν.withDensity a).map T = ν.withDensity a := by
  ext s hs
  rw [Measure.map_apply ht.measurable hs, withDensity_apply _ (ht.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (ht.measurable hs)]
  have hm : AEMeasurable (s.indicator a) (ν.map T) := by
    rw [ht.map_eq]; exact ha.indicator hs
  have hh := lintegral_map' hm ht.measurable.aemeasurable
  rw [ht.map_eq] at hh
  rw [hh]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  by_cases h : T x ∈ s
  · rw [indicator_of_mem (show x ∈ T ⁻¹' s from h),indicator_of_mem h,hx]
  · rw [indicator_of_notMem (show x ∉ T ⁻¹' s from h),indicator_of_notMem h]

theorem part_iso {ν : Measure X} {a : X → ℝ} {p : X → V} {T : X → X}
    (ht : MeasurePreserving T ν ν) (ha : Measurable a) (hp : Measurable p)
    (R : V ≃ₗᵢ[ℝ] V) (hw : ∀ x, a (T x) = a x) (he : ∀ x, p (T x) = R (p x)) :
    (part ν a p).map R = part ν a p := by
  have hi := invariant_density ht ha.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => congrArg ENNReal.ofReal (hw x))
  have heq : R ∘ p = p ∘ T := funext fun x => (he x).symm
  unfold part
  rw [Measure.map_map R.continuous.measurable hp, heq, ← Measure.map_map hp ht.measurable, hi]

end Approx

end Matter
end

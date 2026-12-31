-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverTesting
public import Matter.Proofs.RecoverRot

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

def E (v : V) := ENNReal.ofReal (e v)
def weighted (D : V → ℝ≥0∞) := (volume : Measure V).withDensity (D * E)
def proj (D : V → ℝ≥0∞) := (weighted D).map e

theorem E_meas : Measurable E := e_cont.measurable.ennreal_ofReal

theorem proj_apply {D : V → ℝ≥0∞} {S : Set ℝ} (hs : MeasurableSet S) :
    proj D S = ∫⁻ v, (e ⁻¹' S).indicator E v * D v := by
  rw [proj,weighted,Measure.map_apply e_cont.measurable hs,
    withDensity_apply _ (e_cont.measurable hs),← lintegral_indicator (e_cont.measurable hs)]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ e ⁻¹' S
  · simp [hv,mul_comm]
  · simp [hv]

theorem Solution.proj_leg (h : Solution κ g J μ f) {q : Triple → V} {b : Bool}
    (hc : Channel q b) (T) :
    leg κ (history μ T) q = proj (sumRate κ f b T) := by
  ext S hs
  have hp := (e_cont.measurable.comp hc.role.meas) hs
  have ha := E_meas.indicator (e_cont.measurable hs)
  have hat (v) : (e ⁻¹' S).indicator E v ≠ ⊤ := by
    by_cases hv : v ∈ e ⁻¹' S <;> simp [hv,E]
  rw [proj_apply hs,← h.history_eq hc T ha hat,leg,
    Measure.map_apply (e_cont.measurable.comp hc.role.meas) hs,
    withDensity_apply _ hp,← lintegral_indicator hp]
  apply lintegral_congr
  intro p
  by_cases hv : e (q p) ∈ S
  · simp [hv,density,E,ENNReal.ofReal_mul (e_nn _)]
  · simp [hv]

theorem Solution.proj_mass (h : Solution κ g J μ f) (ht : 0 ≤ t) :
    moment (μ t) = proj (F f t) := by
  have he : μ t = volume.withDensity (F f t) := (h.eq _ ht).symm
  rw [he,proj,weighted,withDensity_mul _ (show Measurable (F f t) from h.fm.of_uncurry_left) E_meas]
  rfl

theorem Solution.proj_finite (h : Solution κ g J μ f) (b T) :
    IsFiniteMeasure (proj (sumRate κ f b T)) := by
  cases b
  · rw [← h.proj_leg .in₁]; exact leg_finite h.toFamily role₁ T
  · rw [← h.proj_leg .out₁]; exact leg_finite h.toFamily role₃ T

theorem Solution.proj_iso (h : Solution κ g J μ f) (b T) : Isotropic (weighted (sumRate κ f b T)) := by
  intro R
  apply invariant_density R.measurePreserving ((h.sum_meas b T).mul E_meas).aemeasurable
  apply ae_of_all
  intro v
  simp only [Pi.mul_apply,sumRate,h.rate_rot,E,e,LinearIsometryEquiv.norm_map]

end Recover

end Matter
end

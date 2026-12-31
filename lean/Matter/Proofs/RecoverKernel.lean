-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverAC

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

open ProbabilityTheory

/-- A common density for the whole family, with no uniform mass bound in time. -/
theorem common_density {ν : ℝ → Measure ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hm : Measurable ν) (hf : ∀ t, IsFiniteMeasure (ν t)) (ha : ∀ t, ν t ≪ ρ) :
    ∃ d : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry d) ∧
      ∀ t, ρ.withDensity (d t) = ν t := by
  let c := fun t => 1 + ν t univ
  have hc : Measurable c := measurable_const.add ((Measure.measurable_coe MeasurableSet.univ).comp hm)
  have hn (t) : c t ≠ 0 := by simp [c]
  have ht (t) : c t ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,measure_ne_top _ _⟩
  let κ : ProbabilityTheory.Kernel ℝ ℝ :=
    ⟨fun t => (c t)⁻¹ • ν t, Measure.measurable_of_measurable_coe _ fun S hS =>
      hc.inv.mul ((Measure.measurable_coe hS).comp hm)⟩
  have : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun t => ?_⟩
    change (c t)⁻¹ * ν t univ ≤ 1
    calc
      _ ≤ (c t)⁻¹ * c t := mul_le_mul_right (le_add_self) _
      _ = 1 := ENNReal.inv_mul_cancel (hn t) (ht t)
  let η : ProbabilityTheory.Kernel ℝ ℝ := ProbabilityTheory.Kernel.const ℝ ρ
  have : IsFiniteKernel η := by unfold η; infer_instance
  refine ⟨fun t => c t • κ.rnDeriv η t, ?_, fun t => ?_⟩
  · exact (hc.comp measurable_fst).mul (κ.measurable_rnDeriv η)
  have h : κ t ≪ η t := (ha t).smul_left _
  have he : ρ.withDensity (κ.rnDeriv η t) = κ t := by
    change (η t).withDensity (κ.rnDeriv η t) = _
    rw [withDensity_congr_ae (κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := t))]
    exact (κ t).withDensity_rnDeriv_eq _ h
  rw [withDensity_smul _ (κ.measurable_rnDeriv_right η t),he]
  change c t • (c t)⁻¹ • ν t = _
  rw [smul_smul, ENNReal.mul_inv_cancel (hn t) (ht t),one_smul]

theorem lift_density (ρ : Measure V) {d : ℝ → ℝ≥0∞} (hd : Measurable d) :
    (ρ.withDensity (fun v => d (e v))).map e = (ρ.map e).withDensity d := by
  ext S hs
  rw [Measure.map_apply e_cont.measurable hs,withDensity_apply _ (e_cont.measurable hs),
    withDensity_apply _ hs,setLIntegral_map hs hd e_cont.measurable]

end Recover

end Matter
end

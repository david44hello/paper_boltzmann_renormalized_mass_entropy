-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverIsotropic

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

theorem point_mass {μ : Measure V} [IsFiniteMeasure μ] (h : Isotropic μ) (w : V) (hw : w ≠ 0) :
    μ {w} = 0 := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let p := fun σ : Direction => ‖w‖ • σ.val
  let F := fun σ => ({p σ} : Set V).indicator (fun _ => (1:ℝ≥0∞))
  have hp : Continuous p := by unfold p; fun_prop
  have hm : Measurable (Function.uncurry F) := by
    let S := {z : Direction × V | z.2 = p z.1}
    have hs : MeasurableSet S := (isClosed_eq continuous_snd
      (hp.comp continuous_fst)).measurableSet
    have he : Function.uncurry F = S.indicator (fun _ => (1:ℝ≥0∞)) := by
      funext z
      by_cases h : z.2 = p z.1 <;> simp only [Function.uncurry,F,S,indicator,mem_ofPred_eq,mem_singleton_iff,h]
    rw [he]; exact measurable_const.indicator hs
  have he (σ : Direction) : (∫⁻ v, F σ v ∂μ) = μ {w} := by
    obtain ⟨R,hR⟩ := rotation (show ‖w‖ = ‖p σ‖ from (scaled_radius (norm_pos_iff.mpr hw) σ).symm)
    unfold F
    rw [lintegral_indicator (measurableSet_singleton _),lintegral_one,Measure.restrict_apply_univ,
      ← hR,← h R, Measure.map_apply R.continuous.measurable (measurableSet_singleton _), h R]
    congr 1
    ext v; simp
  have hz (v : V) : (∫⁻ σ, F σ v ∂angular) = 0 := by
    have hd (σ τ : Direction) : ‖(v - p σ) - (v - p τ)‖ = ‖w‖ * ‖σ.val - τ.val‖ := by
      unfold p
      rw [sub_sub_sub_cancel_left,norm_sub_rev,← smul_sub,norm_smul,Real.norm_eq_abs,abs_norm]
    have hh := image_cap (F := fun σ => v - p σ) le_rfl (norm_pos_iff.mpr hw) hd
    simp only [nonpos_iff_eq_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,ENNReal.ofReal_zero] at hh
    have ha : ∀ᵐ σ ∂angular, v ≠ p σ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hh] with σ hs
      intro ht
      exact hs (by simp [ht])
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [ha] with σ hσ
    exact indicator_of_notMem (show v ∉ ({p σ} : Set V) from hσ) _
  have hi := lintegral_lintegral_swap (μ := angular) (ν := μ) hm.aemeasurable
  simp_rw [he,hz] at hi
  simpa using hi

theorem no_points {μ : Measure V} [IsFiniteMeasure μ] (h : Isotropic μ) (hz : μ {0} = 0) :
    NullSingletonClass μ := by
  constructor
  intro w
  by_cases hw : w = 0
  · rwa [hw]
  exact point_mass h w hw

end Recover

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.OscMean
public import Matter.Proofs.WindowBuild

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Rotate a fixed probe while keeping the other velocity distributed
according to an isotropic measure. No choice of a measurable rotation
as a function of the probe is needed. -/
theorem rotate_freq {μ : Measure V} [IsFiniteMeasure μ] (h : Isotropic μ)
    {w : V} (hw : w ≠ 0) :
    (∫⁻ v in ({0} : Set V)ᶜ, ENNReal.ofReal (freq (v-w)) ∂μ) ≤
      ∫⁻ v in ({0} : Set V)ᶜ, ENNReal.ofReal (16 * osc (max ‖v‖ ‖w‖)) ∂μ := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let S := ({0} : Set V)ᶜ
  let F := fun (σ : Direction) (v : V) => ENNReal.ofReal (freq (v - ‖w‖ • σ.val))
  have hm : Measurable (Function.uncurry F) :=
    (freq_meas.comp (by fun_prop :
      Measurable (fun p : Direction × V => p.2 - ‖w‖ • p.1.val))).ennreal_ofReal
  have hp := norm_pos_iff.mpr hw
  have hr (σ : Direction) : (∫⁻ v in S, F σ v ∂μ) =
      ∫⁻ v in S, ENNReal.ofReal (freq (v-w)) ∂μ := by
    obtain ⟨R, hR⟩ : ∃ R : V ≃ₗᵢ[ℝ] V, R w = ‖w‖ • σ.val :=
      ⟨_, Submodule.reflection_sub (scaled_radius hp σ).symm⟩
    have hS : MeasurableSet S := (measurableSet_singleton _).compl
    have hu : Measurable (S.indicator (F σ)) :=
      (hm.comp (measurable_const.prodMk measurable_id)).indicator hS
    rw [← lintegral_indicator hS, ← h R, lintegral_map hu R.continuous.measurable, h,
      ← lintegral_indicator hS]
    apply lintegral_congr
    intro v
    by_cases hv : v = 0
    · simp [S, hv]
    have hv' : R v ≠ 0 := by simpa using hv
    have ht : R (v-w) = 0 ↔ v-w = 0 := by simp [sub_eq_zero]
    rw [indicator_of_mem (show R v ∈ S from hv'), indicator_of_mem (show v ∈ S from hv)]
    simp only [F, ← hR, ← map_sub, freq, ht, LinearIsometryEquiv.norm_map]
  have he : (∫⁻ σ, ∫⁻ v in S, F σ v ∂μ ∂angular) =
      ∫⁻ v in S, ENNReal.ofReal (freq (v-w)) ∂μ := by
    simp_rw [hr]
    simp
  rw [← he, lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_mono fun v => osc_mean v hp

theorem off_freq_bound {μ : Measure V} [IsFiniteMeasure μ] (h : Isotropic μ)
    {w : V} (hw : w ≠ 0) {r δ : ℝ} (hwr : ‖w‖ ≤ r)
    (hs : annulusMass μ r ≤ ENNReal.ofReal δ) :
    (∫⁻ v in ({0} : Set V)ᶜ, ENNReal.ofReal (freq (v-w)) ∂μ) ≤
      16 * (collisionFrequency osc μ + ENNReal.ofReal (freq w) * ENNReal.ofReal δ) := by
  let S := ({0} : Set V)ᶜ
  let T : Set V := {v | ‖v‖ ≤ r}
  have hT : MeasurableSet T := measurableSet_le measurable_norm measurable_const
  let f := fun v : V => ENNReal.ofReal (osc ‖v‖)
  let g := T.indicator (fun _ => ENNReal.ofReal (freq w))
  have hg : Measurable g := measurable_const.indicator hT
  have hb : (∫⁻ v in S, g v ∂μ) ≤ ENNReal.ofReal (freq w) * ENNReal.ofReal δ := by
    unfold g
    rw [lintegral_indicator hT, lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply hT, inter_comm]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  refine (rotate_freq h hw).trans ?_
  have he : (∫⁻ v in S, 16 * (f v + g v) ∂μ) ≤
      16 * (collisionFrequency osc μ + ENNReal.ofReal (freq w) * ENNReal.ofReal δ) := by
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ hg]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity)
  refine le_trans (lintegral_mono ?_) he
  intro v
  dsimp only
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖w‖ ‖v‖ with hv|hv
  · rw [max_eq_left hv]
    exact le_add_right le_rfl
  · rw [max_eq_right hv]
    unfold g
    rw [indicator_of_mem (show v ∈ T from hv.trans hwr), freq_pos hw]
    exact le_add_left le_rfl

end Matter
end

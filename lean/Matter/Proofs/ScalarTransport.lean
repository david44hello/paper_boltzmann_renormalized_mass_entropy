-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RenormIntegrable
public import Matter.Proofs.TimeBalance

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem bounded_factor {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H k : X → ℝ} (hi : Integrable H μ) (hm : Measurable k)
    {C : ℝ} (hb : ∀ᵐ z ∂μ, |k z| ≤ C) :
    Integrable (fun z => H z * k z) μ := by
  apply (hi.abs.mul_const C).mono' (hi.1.mul hm.aestronglyMeasurable)
  filter_upwards [hb] with z hz
  change ‖H z * k z‖ ≤ |H z| * C
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem time_factor {Ω : Region} {T : ℝ} {H : SpaceTime → ℝ} {k : ℝ → ℝ}
    (hi : Integrable H (timePhase Ω 0 T)) (hc : Continuous k) :
    Integrable (fun z => H z * k z.1) (timePhase Ω 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn k (Icc 0 T))
  refine bounded_factor hi (hc.measurable.comp measurable_fst) (C := C) ?_
  have hle := timePhase_le (Ω := Ω) (T := T) le_rfl le_rfl
  refine ae_mono hle ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
  simpa only [Real.norm_eq_abs] using hC z.1 hz.1

theorem scalar_of_global {Ω : Region} {T : ℝ} {H K : SpaceTime → ℝ}
    (hi : Integrable H (timePhase Ω 0 T)) (hk : Integrable K (timePhase Ω 0 T))
    (he : ∀ ρ, testTime T ρ →
      (∫ z, H z * deriv ρ z.1 + K z * ρ z.1 ∂timePhase Ω 0 T) = 0) :
    scalarEquation T (fun u => ∫ p, H (u,p) ∂phase Ω)
      (fun u => ∫ p, K (u,p) ∂phase Ω) := by
  letI : SFinite (phase Ω) := by cases Ω <;> simp only [phase,space] <;> infer_instance
  intro ρ hρ
  have h := he ρ hρ
  have h₁ := time_factor hi (hρ.1.continuous_deriv (by simp [smoothOrder]))
  have h₂ := time_factor hk hρ.1.continuous
  have hi' : Integrable (fun z => H z * deriv ρ z.1 + K z * ρ z.1)
      (timePhase Ω 0 T) := h₁.add h₂
  refine Eq.trans ?_ h
  unfold timePhase
  rw [integral_prod _ hi']
  refine integral_congr_ae ?_
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with u hu hv
  change (∫ p, H (u,p) ∂phase Ω) * deriv ρ u + (∫ p, K (u,p) ∂phase Ω) * ρ u =
    ∫ p, H (u,p) * deriv ρ u + K (u,p) * ρ u ∂phase Ω
  rw [integral_add hu hv, integral_mul_const, integral_mul_const]

theorem transport_of_boundary (bound : BoundaryStep) : TransportStep := by
  intro Ω B F T hΩ ht sol _ hi β hb hz s t hs hst ht'
  letI : SFinite (phase Ω) := by cases Ω <;> simp only [phase,space] <;> infer_instance
  obtain ⟨h₁,h₂⟩ := beta_pair_integrable sol hi hb hz
  have he := scalar_of_global h₁ h₂ (bound Ω B F T hΩ ht sol β hb hz h₁ h₂)
  have hsub : timePhase Ω s t ≤ timePhase Ω 0 T :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc hs ht') le_rfl) le_rfl
  have heq := scalar_balance hs hst ht' (renorm_continuous sol hb hz)
    h₂.integral_prod_left he
  exact heq.trans (integral_prod _ (h₂.mono_measure hsub)).symm

end Matter
end

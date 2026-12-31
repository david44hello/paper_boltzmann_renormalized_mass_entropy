-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem nonnegative_on_phase {Ω : Region} {g : State} (hn : ∀ᵐ p, 0 ≤ g p) :
    ∀ᵐ p ∂phase Ω, 0 ≤ g p := by
  have hspace : space Ω ≤ (volume : Measure V) := by
    cases Ω with
    | box d => exact Measure.restrict_le_self
    | whole => exact le_rfl
  have hphase : phase Ω ≤ (volume : Measure Phase) := by
    change (space Ω).prod (volume : Measure V) ≤ (volume : Measure V).prod volume
    exact Measure.prod_mono hspace le_rfl
  exact ae_mono hphase hn

theorem integral_energy {Ω : Region} {g : State} (hi : Integrable g (phase Ω))
    (hn : ∀ᵐ p, 0 ≤ g p) (he : totalEnergy Ω g ≠ ⊤) :
    Integrable (fun p : Phase => ‖p.2‖^2 * g p) (phase Ω) ∧
    Integrable (fun p : Phase => ‖p.2‖ * g p) (phase Ω) := by
  have hp := nonnegative_on_phase (Ω := Ω) hn
  have hm : Continuous (fun p : Phase => ‖p.2‖) := continuous_snd.norm
  have h₂ : Integrable (fun p : Phase => ‖p.2‖^2 * g p) (phase Ω) := by
    refine ⟨(hm.pow 2).aestronglyMeasurable.mul hi.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.mpr he
    · filter_upwards [hp] with p h
      exact mul_nonneg (sq_nonneg _) h
  refine ⟨h₂, (hi.add h₂).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_⟩
  filter_upwards [hp] with p h
  change ‖‖p.2‖ * g p‖ ≤ g p + ‖p.2‖^2 * g p
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h)]
  have hb : ‖p.2‖ ≤ 1 + ‖p.2‖^2 := by
    nlinarith [sq_nonneg (‖p.2‖ - 1)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hb h

theorem density_slices {Ω : Region} {g : State} (hi : Integrable g (phase Ω))
    (hn : ∀ᵐ p, 0 ≤ g p) (he : totalEnergy Ω g ≠ ⊤) :
    ∀ᵐ x ∂space Ω, Integrable (slice g x) ∧ kinetic (slice g x) ∧
      ∀ᵐ v, 0 ≤ slice g x v := by
  letI : SFinite (space Ω) := by
    cases Ω <;> simp only [space] <;> infer_instance
  have h₂ := (integral_energy hi hn he).1
  have hp := nonnegative_on_phase (Ω := Ω) hn
  unfold phase at hi h₂ hp
  have hs : ∀ᵐ x ∂space Ω, Integrable (slice g x) := by
    first
    | exact hi.prod_right_ae
    | exact hi.prod_left_ae
  have hk : ∀ᵐ x ∂space Ω, kinetic (slice g x) := by
    first
    | exact h₂.prod_right_ae
    | exact h₂.prod_left_ae
  filter_upwards [hs, hk, Measure.ae_ae_of_ae_prod hp] with x hx hx₂ hxn
  exact ⟨hx, hx₂, hxn⟩
end Matter
end

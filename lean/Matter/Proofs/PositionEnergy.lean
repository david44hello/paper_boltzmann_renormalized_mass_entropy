-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip
public import Matter.Proofs.SpatialMoments
public import Matter.Proofs.MassBound

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem energy_time {B : Kernel} {F : Trajectory} {T E : ℝ}
    (sol : Solution .whole B (Icc 0 T) F) (he : ∀ u ∈ Icc 0 T,
      totalEnergy .whole (F u) ≤ ENNReal.ofReal E)
    (hi : Integrable (Function.uncurry F) (timePhase .whole 0 T)) :
    Integrable (fun z : SpaceTime => ‖z.2.2‖ * F z.1 z.2) (timePhase .whole 0 T) ∧
    ∀ u ∈ Icc 0 T, (∫ p : Phase, ‖p.2‖^2 * F u p) ≤ max E 0 := by
  have hne : ∀ u ∈ Icc 0 T, totalEnergy .whole (F u) ≠ ⊤ := fun u hu =>
    (lt_of_le_of_lt (he u hu) ENNReal.ofReal_lt_top).ne
  have h_energy : ∀ u ∈ Icc 0 T, (∫ p : Phase, ‖p.2‖^2 * F u p) ≤ max E 0 := by
    intro u hu
    have hint2 : Integrable (fun p : Phase => ‖p.2‖^2 * F u p) (phase .whole) :=
      (integral_energy (sol.integrable u hu) (sol.nonneg u hu) (hne u hu)).1
    have hnn2 : 0 ≤ᵐ[phase .whole] fun p : Phase => ‖p.2‖^2 * F u p := by
      filter_upwards [nonnegative_on_phase (sol.nonneg u hu)] with p hp
      exact mul_nonneg (sq_nonneg _) hp
    have hle : ENNReal.ofReal (∫ p : Phase, ‖p.2‖^2 * F u p) ≤ ENNReal.ofReal E := by
      calc ENNReal.ofReal (∫ p : Phase, ‖p.2‖^2 * F u p)
          = totalEnergy .whole (F u) := ofReal_integral_eq_lintegral_ofReal hint2 hnn2
        _ ≤ ENNReal.ofReal E := he u hu
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right E 0)).mp
      (hle.trans (ENNReal.ofReal_le_ofReal (le_max_left E 0)))
  refine ⟨?_, h_energy⟩
  haveI : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hcont : Continuous (fun z : SpaceTime => ‖z.2.2‖) :=
    continuous_norm.comp (continuous_snd.comp continuous_snd)
  have hf_meas : AEStronglyMeasurable (fun z : SpaceTime => ‖z.2.2‖ * F z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Phase)) :=
    hcont.aestronglyMeasurable.mul hi.aestronglyMeasurable
  change Integrable (fun z : SpaceTime => ‖z.2.2‖ * F z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod (volume : Measure Phase))
  rw [integrable_prod_iff hf_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (integral_energy (sol.integrable u hu) (sol.nonneg u hu) (hne u hu)).2
  · obtain ⟨M, _, hM⟩ := sol.bounded_mass
    refine (integrable_const (M + max E 0)).mono' hf_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have h_int := integral_energy (sol.integrable u hu) (sol.nonneg u hu) (hne u hu)
    have h_le : (fun p : Phase => ‖‖p.2‖ * F u p‖) ≤ᵐ[volume]
        fun p : Phase => F u p + ‖p.2‖^2 * F u p := by
      filter_upwards [sol.nonneg u hu] with p hp
      have h1 : ‖p.2‖ ≤ 1 + ‖p.2‖^2 := by
        have hsq : (‖p.2‖ - 1) ^ 2 = ‖p.2‖ ^ 2 - 2 * ‖p.2‖ + 1 := by ring
        linarith [sq_nonneg (‖p.2‖ - 1), norm_nonneg p.2]
      calc ‖‖p.2‖ * F u p‖
          = ‖p.2‖ * F u p := Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hp)
        _ ≤ (1 + ‖p.2‖^2) * F u p := mul_le_mul_of_nonneg_right h1 hp
        _ = F u p + ‖p.2‖^2 * F u p := by ring
    have h_nn : 0 ≤ ∫ p : Phase, ‖‖p.2‖ * F u p‖ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg h_nn]
    calc ∫ p : Phase, ‖‖p.2‖ * F u p‖
        ≤ ∫ p : Phase, (F u p + ‖p.2‖^2 * F u p) :=
          integral_mono_ae h_int.2.norm ((sol.integrable u hu).add h_int.1) h_le
      _ = (∫ p : Phase, F u p) + (∫ p : Phase, ‖p.2‖^2 * F u p) :=
          integral_add (sol.integrable u hu) h_int.1
      _ ≤ M + max E 0 := add_le_add (hM u hu) (h_energy u hu)
end Matter
end

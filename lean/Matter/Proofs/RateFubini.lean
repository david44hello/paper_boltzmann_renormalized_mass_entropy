-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem rate_space_sfinite (Ω : Region) : SFinite (space Ω) := by
  cases Ω <;> simp only [space] <;> infer_instance

private theorem rate_phase_sfinite (Ω : Region) : SFinite (phase Ω) := by
  letI : SFinite (space Ω) := rate_space_sfinite Ω
  unfold phase
  infer_instance

open MeasureTheory.Measure in
private theorem rate_lintegral_prod {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ := by
  apply lintegral_prod <;> exact hf

open MeasureTheory.Measure in
theorem phase_lintegral (Ω : Region) (s t : ℝ) (q : SpaceTime → ℝ≥0∞)
    (hq : AEMeasurable q (timePhase Ω s t)) :
    (∫⁻ z, q z ∂timePhase Ω s t) =
      ∫⁻ u in Icc s t, ∫⁻ x, ∫⁻ v, q (u, x, v) ∂volume ∂space Ω := by
  letI : SFinite (space Ω) := rate_space_sfinite Ω
  letI : SFinite (phase Ω) := rate_phase_sfinite Ω
  unfold timePhase at hq ⊢
  rw [rate_lintegral_prod hq]
  apply lintegral_congr_ae
  have hsec : ∀ᵐ u ∂(volume.restrict (Icc s t)),
      AEMeasurable (fun p : Phase => q (u, p)) (phase Ω) := by
    obtain ⟨g, hg, hqg⟩ := hq
    have heq : ∀ᵐ z ∂(volume.restrict (Icc s t)).prod (phase Ω),
        q z = g z := hqg
    filter_upwards [ae_ae_of_ae_prod heq] with u hu
    have hpair : Measurable (fun p : Phase => (u, p)) :=
      measurable_const.prodMk measurable_id
    exact ⟨fun p => g (u, p), hg.comp hpair, hu⟩
  filter_upwards [hsec] with u hu
  unfold phase at hu ⊢
  exact rate_lintegral_prod hu

theorem count_on_interval {Ω : Region} {B : Kernel} {s t T : ℝ} {F : Trajectory}
    (hs : 0 ≤ s) (ht : t ≤ T) (hN : number Ω B F 0 T ≠ ⊤)
    (hq : AEMeasurable (eventRate B F false) (timePhase Ω s t)) :
    (∫⁻ z, eventRate B F false z ∂timePhase Ω s t) ≠ ⊤ := by
  letI : SFinite (phase Ω) := rate_phase_sfinite Ω
  unfold timePhase at hq ⊢
  rw [rate_lintegral_prod hq]
  change number Ω B F s t ≠ ⊤
  have hle : number Ω B F s t ≤ number Ω B F 0 T := by
    unfold number
    exact lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc hs ht) le_rfl) le_rfl
  exact ne_top_of_le_ne_top hN hle

end Matter
end

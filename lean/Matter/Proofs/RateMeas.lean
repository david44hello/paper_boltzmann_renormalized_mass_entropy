-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem timePhase_le {Ω : Region} {T s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) :
    timePhase Ω s t ≤
      (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) := by
  have hΩ : ∃ S : Set Phase, phase Ω = volume.restrict S := by
    cases Ω with
    | whole =>
      refine ⟨univ, ?_⟩
      rw [Measure.restrict_univ] <;> rfl
    | box d =>
      refine ⟨cube ×ˢ (univ : Set V), ?_⟩
      change (volume.restrict cube).prod (volume : Measure V) =
        ((volume : Measure V).prod (volume : Measure V)).restrict
          (cube ×ˢ univ)
      rw [← Measure.prod_restrict, Measure.restrict_univ]
  obtain ⟨S, hS⟩ := hΩ
  unfold timePhase
  rw [hS, Measure.prod_restrict]
  change ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict
      (Icc s t ×ˢ S) ≤
    ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict
      (Icc 0 T ×ˢ univ)
  apply Measure.restrict_mono_set
  exact Set.prod_mono (Icc_subset_Icc hs ht) (subset_univ S)

open MeasureTheory.Measure in
theorem density_nonneg_ae {Ω : Region} {T : ℝ} {B : Kernel}
    {F : Trajectory} (sol : Solution Ω B (Icc 0 T) F) :
    ∀ᵐ z ∂(volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ),
      0 ≤ Function.uncurry F z := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hprod :
      (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) =
        μ.prod (volume : Measure Phase) := by
    change ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict
        (Icc 0 T ×ˢ univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf := sol.measurable.aemeasurable
  rw [hprod] at hf ⊢
  let g := hf.mk (Function.uncurry F)
  have hg : Measurable g := hf.measurable_mk
  have he : ∀ᵐ z ∂μ.prod (volume : Measure Phase),
      Function.uncurry F z = g z := hf.ae_eq_mk
  have hgn : ∀ᵐ z ∂μ.prod (volume : Measure Phase), 0 ≤ g z := by
    have hbad : MeasurableSet {z : SpaceTime | ¬ 0 ≤ g z} :=
      (measurableSet_le measurable_const hg).compl
    rw [ae_iff, Measure.prod_apply hbad]
    trans ∫⁻ _u : ℝ, (0 : ℝ≥0∞) ∂μ
    · apply lintegral_congr_ae
      have hmem : ∀ᵐ u ∂μ, u ∈ Icc 0 T :=
        ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem, ae_ae_of_ae_prod he] with u hu heu
      have hgu : ∀ᵐ p : Phase, 0 ≤ g (u, p) := by
        filter_upwards [sol.nonneg u hu, heu] with p hp hep
        rw [← hep]
        exact hp
      exact ae_iff.mp hgu
    · simp
  filter_upwards [he, hgn] with z hz hgz
  rw [hz]
  exact hgz

theorem localRate_measurable {T : ℝ}
    {q : SpaceTime → ℝ≥0∞} {g : SpaceTime → ℝ}
    (hr : LocalRate volume (Icc 0 T ×ˢ univ) q g)
    (hg : AEMeasurable g (volume.restrict (Icc 0 T ×ˢ univ)))
    (hn : ∀ᵐ z ∂volume.restrict (Icc 0 T ×ˢ univ), 0 ≤ g z) :
    AEMeasurable q (volume.restrict (Icc 0 T ×ˢ univ)) := by
  let μ : Measure SpaceTime := volume.restrict (Icc 0 T ×ˢ univ)
  have hq : AEMeasurable (fun z => (q z).toReal / (1 + g z)) μ :=
    hr.2.aestronglyMeasurable.aemeasurable
  have hd : AEMeasurable (fun z => 1 + g z) μ :=
    aemeasurable_const.add hg
  refine (hq.mul hd).ennreal_ofReal.congr ?_
  filter_upwards [hr.1, hn] with z hz hgz
  change ENNReal.ofReal ((q z).toReal / (1 + g z) * (1 + g z)) = q z
  have hpos : 0 < 1 + g z := add_pos_of_pos_of_nonneg zero_lt_one hgz
  rw [div_mul_cancel₀ _ hpos.ne', ENNReal.ofReal_toReal hz]

theorem rate_measurable {Ω : Region} {T s t : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) (hs : 0 ≤ s) (ht : t ≤ T) :
    AEMeasurable (Function.uncurry F) (timePhase Ω s t) ∧
    ∀ gain, AEMeasurable (eventRate B F gain) (timePhase Ω s t) := by
  have hle := timePhase_le (Ω := Ω) hs ht
  have hf := sol.measurable.aemeasurable
  refine ⟨hf.mono_measure hle, ?_⟩
  intro gain
  have hr : LocalRate volume (Icc 0 T ×ˢ univ)
      (eventRate B F gain) (Function.uncurry F) := sol.rates gain
  exact (localRate_measurable hr hf (density_nonneg_ae sol)).mono_measure hle

end Matter
end

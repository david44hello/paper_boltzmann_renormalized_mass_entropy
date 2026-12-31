-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Substitution on an interval with integrable density. -/
theorem mass_substitution (a b : ℝ) (hab : a ≤ b) (ρ : ℝ → ℝ)
    (hr : IntegrableOn ρ (Icc a b)) (hn : ∀ x, 0 ≤ ρ x)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in Icc a b, ENNReal.ofReal (ρ x) * φ (∫ y in Icc a x, ρ y)) =
      ∫⁻ z in Icc 0 (∫ y in Icc a b, ρ y), φ z := by
  let ρ' : ℝ → ℝ := (Icc a b).indicator ρ
  let G : ℝ → ℝ := fun x => ∫ y in Iic x, ρ' y
  have hr' : Integrable ρ' volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hr
  have hn' : ∀ x, 0 ≤ ρ' x := fun x =>
    Set.indicator_nonneg (fun y _ => hn y) x
  have hG_eq : ∀ x, G x = ∫ y in Icc a (min x b), ρ y := by
    intro x
    change (∫ y in Iic x, (Icc a b).indicator ρ y) = _
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hI : Icc a b ∩ Iic x = Icc a (min x b) := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
      tauto
    rw [hI]
  have hG_on : ∀ x ∈ Icc a b, G x = ∫ y in Icc a x, ρ y := fun x hx => by
    rw [hG_eq, min_eq_left hx.2]
  have hG_a : G a = 0 := by
    rw [hG_eq, min_eq_left hab, Set.Icc_self]
    have h0 : volume.restrict ({a} : Set ℝ) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton a)
    rw [h0, integral_zero_measure]
  have hG_b : G b = ∫ y in Icc a b, ρ y := by
    rw [hG_eq, min_self]
  have hG_nonneg : ∀ x, 0 ≤ G x := fun x => integral_nonneg hn'
  have hG_mono : Monotone G := by
    intro s t hst
    exact setIntegral_mono_set hr'.integrableOn (Eventually.of_forall hn')
      (Eventually.of_forall (Iic_subset_Iic.mpr hst))
  have hG_le_b : ∀ x, G x ≤ G b := by
    intro x
    by_cases hxb : x ≤ b
    · exact hG_mono hxb
    · rw [hG_eq, min_eq_right (le_of_not_ge hxb), ← hG_b]
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hG_ind : G = fun x => ∫ y, (Iic x).indicator ρ' y := by
      ext x
      exact (integral_indicator measurableSet_Iic).symm
    rw [hG_ind]
    have h_cont : ∀ᵐ y ∂volume,
        Tendsto (fun x => (Iic x).indicator ρ' y) (𝓝 x₀) (𝓝 ((Iic x₀).indicator ρ' y)) := by
      have hne : ∀ᵐ y ∂volume, y ≠ x₀ := by
        rw [ae_iff]
        have hset : {y : ℝ | ¬ y ≠ x₀} = {x₀} := by ext y; simp
        rw [hset]
        exact measure_singleton x₀
      filter_upwards [hne] with y hy
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · filter_upwards [Ioi_mem_nhds hlt] with x hx
        simp only [Set.indicator_apply, mem_Iic, ite_eq_left (le_of_lt hlt), ite_eq_left (le_of_lt hx)]
      · filter_upwards [Iio_mem_nhds hgt] with x hx
        simp only [Set.indicator_apply, mem_Iic, ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_le_of_gt hx)]
    exact tendsto_integral_filter_of_dominated_convergence ρ'
      (Eventually.of_forall fun x => (hr'.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun y => by
        by_cases hxy : y ≤ x
        · simp only [Set.indicator_apply, mem_Iic, ite_eq_left hxy, Real.norm_eq_abs,
            abs_of_nonneg (hn' y)]
          exact le_rfl
        · simp only [Set.indicator_apply, mem_Iic, ite_eq_right hxy, norm_zero]
          exact hn' y)
      hr'
      h_cont
  let μ : Measure ℝ := (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (ρ x))
  let ν : Measure ℝ := volume.restrict (Icc 0 (G b))
  have hG_meas : Measurable G := hG_cont.measurable
  have hμ_univ : μ univ = ENNReal.ofReal (G b) := by
    change ((volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (ρ x))) univ = _
    rw [withDensity_apply (f := _) MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hr (Eventually.of_forall hn), hG_b]
  have hmap_univ : (μ.map G) univ = ENNReal.ofReal (G b) := by
    rw [Measure.map_apply hG_meas MeasurableSet.univ, Set.preimage_univ, hμ_univ]
  haveI : IsFiniteMeasure (μ.map G) := ⟨by rw [hmap_univ]; exact ENNReal.ofReal_lt_top⟩
  have hIic : ∀ z : ℝ, (μ.map G) (Iic z) = ν (Iic z) := by
    intro z
    rw [Measure.map_apply hG_meas measurableSet_Iic]
    change μ (G ⁻¹' Iic z) = (volume.restrict (Icc 0 (G b))) (Iic z)
    rw [Measure.restrict_apply measurableSet_Iic]
    by_cases hz0 : z < 0
    · have h1 : G ⁻¹' Iic z = ∅ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        linarith [hG_nonneg x]
      have h2 : Iic z ∩ Icc 0 (G b) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨hyz, hy0, _⟩
        linarith
      rw [h1, h2, measure_empty, measure_empty]
    · replace hz0 : 0 ≤ z := not_lt.mp hz0
      by_cases hzb : G b < z
      · have h1 : G ⁻¹' Iic z = univ := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          exact (hG_le_b x).trans (le_of_lt hzb)
        have h2 : Iic z ∩ Icc 0 (G b) = Icc 0 (G b) := by
          ext y
          simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun h => h.2, fun h => ⟨h.2.trans (le_of_lt hzb), h⟩⟩
        rw [h1, h2, hμ_univ, Real.volume_Icc, sub_zero]
      · replace hzb : z ≤ G b := not_lt.mp hzb
        let S : Set ℝ := Icc a b ∩ G ⁻¹' Iic z
        have h_ivt : z ∈ G '' Icc a b :=
          intermediate_value_Icc hab hG_cont.continuousOn ⟨by rw [hG_a]; exact hz0, hzb⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := h_ivt
        have hsS : s ∈ S := ⟨hs_mem, le_of_eq hs_eq⟩
        have hS_ne : S.Nonempty := ⟨s, hsS⟩
        have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
        have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hG_cont)
        let t : ℝ := sSup S
        have htS : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
        have ht_mem : t ∈ Icc a b := htS.1
        have hGt : G t = z :=
          le_antisymm htS.2 (hs_eq ▸ hG_mono (le_csSup hS_bdd hsS))
        have hset : G ⁻¹' Iic z ∩ Icc a b = Icc a t := by
          ext x
          constructor
          · rintro ⟨hxG, hxab⟩
            exact ⟨hxab.1, le_csSup hS_bdd ⟨hxab, hxG⟩⟩
          · rintro ⟨hax, hxt⟩
            exact ⟨(hG_mono hxt).trans (le_of_eq hGt), hax, hxt.trans ht_mem.2⟩
        have hLHS : μ (G ⁻¹' Iic z) = ENNReal.ofReal z := by
          change ((volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (ρ x)))
            (G ⁻¹' Iic z) = _
          rw [withDensity_apply (f := _) (measurableSet_Iic.preimage hG_meas)]
          rw [Measure.restrict_restrict (measurableSet_Iic.preimage hG_meas), hset]
          rw [← ofReal_integral_eq_lintegral_ofReal (hr.mono_set (Icc_subset_Icc_right ht_mem.2))
            (Eventually.of_forall hn)]
          rw [← hG_on t ht_mem, hGt]
        have hI : Iic z ∩ Icc 0 (G b) = Icc 0 z := by
          ext y
          simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hzb⟩⟩
        rw [hLHS, hI, Real.volume_Icc, sub_zero]
  have hmap : μ.map G = ν := Measure.ext_of_Iic _ _ hIic
  have h1 : (∫⁻ x in Icc a b, ENNReal.ofReal (ρ x) * φ (∫ y in Icc a x, ρ y)) =
      ∫⁻ x in Icc a b, ENNReal.ofReal (ρ x) * φ (G x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [hG_on x hx]
  have h2 : (∫⁻ x in Icc a b, ENNReal.ofReal (ρ x) * φ (G x)) = ∫⁻ x, φ (G x) ∂μ := by
    have hρ_meas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict (Icc a b)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hr.aestronglyMeasurable.aemeasurable
    have hφG_meas : AEMeasurable (fun x => φ (G x)) (volume.restrict (Icc a b)) :=
      (hφ.comp hG_meas).aemeasurable
    exact (lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Icc a b))
      hρ_meas hφG_meas).symm
  have h3 : ∫⁻ x, φ (G x) ∂μ = ∫⁻ z, φ z ∂(μ.map G) :=
    (lintegral_map hφ hG_meas).symm
  rw [h1, h2, h3, hmap]
  change (∫⁻ z in Icc 0 (G b), φ z) = ∫⁻ z in Icc 0 (∫ y in Icc a b, ρ y), φ z
  rw [hG_b]

end Matter
end

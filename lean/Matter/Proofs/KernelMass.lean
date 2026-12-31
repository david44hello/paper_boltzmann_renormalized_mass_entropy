-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Slab
public import Matter.Proofs.MassSubstitution
public import Matter.Proofs.MassLogIntegral

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

lemma kernel_meas : Measurable kernel := by
  unfold kernel
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

lemma pathMass_symm (ρ : ℝ → ℝ) (x y : ℝ) : pathMass ρ x y = pathMass ρ y x := by
  unfold pathMass
  rw [uIcc_comm]

lemma pathMass_nonneg {ρ : ℝ → ℝ} (hn : ∀ z, 0 ≤ ρ z) (x y : ℝ) :
    0 ≤ pathMass ρ x y := integral_nonneg hn

lemma pathMass_meas {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p : ℝ × ℝ => pathMass ρ p.1 p.2) := by
  classical
  let S := {p : (ℝ × ℝ) × ℝ | p.2 ∈ uIcc p.1.1 p.1.2}
  have hs : MeasurableSet S := by
    have hx : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := by fun_prop
    have hy : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := by fun_prop
    exact (measurableSet_le (hx.min hy) measurable_snd).inter
      (measurableSet_le measurable_snd (hx.max hy))
  have h := ((hρ.comp measurable_snd).indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  convert h.measurable using 1
  funext p
  symm
  rw [pathMass, ← integral_indicator measurableSet_uIcc]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp [S, Set.indicator])

lemma reverse_kernel (m : ℝ) :
    (∫⁻ t in Icc 0 m, kernel (m-t)) = ∫⁻ t in Icc 0 m, kernel t := by
  have he : (fun t => m-t) ⁻¹' Icc 0 m = Icc 0 m := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h := ((volume : Measure ℝ).measurePreserving_sub_left m).setLIntegral_comp_preimage
    (s := Icc 0 m) measurableSet_Icc kernel_meas
  rw [he] at h
  exact h

lemma kernel_value {m : ℝ} (hm : m ∈ Icc 0 1) :
    (∫⁻ z in Icc 0 m, kernel z) = ENNReal.ofReal (9*m - 4*(m * Real.log m)) := by
  rcases hm.1.eq_or_lt with he|hp
  · subst m; simp
  rw [← kernel_log_integral hp hm.2]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ z : ℝ, z ≠ 0 by simp [ae_iff])] with z hz
  exact ite_eq_right hz

lemma kernel_halves {a b : ℝ} (hab : a ≤ b) (ρ : ℝ → ℝ) (hr : IntegrableOn ρ (Icc a b))
    (hn : ∀ x, 0 ≤ ρ x) :
    (∫⁻ x in Icc a b, ENNReal.ofReal (ρ x) * kernel (pathMass ρ a x)) =
      (∫⁻ z in Icc 0 (pathMass ρ a b), kernel z) ∧
    (∫⁻ x in Icc a b, ENNReal.ofReal (ρ x) * kernel (pathMass ρ b x)) =
      (∫⁻ z in Icc 0 (pathMass ρ a b), kernel z) := by
  have he : pathMass ρ a b = ∫ y in Icc a b, ρ y := by rw [pathMass, uIcc_of_le hab]
  constructor
  · rw [he, ← mass_substitution a b hab ρ hr hn kernel kernel_meas]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [pathMass, uIcc_of_le hx.1]
  · rw [← reverse_kernel, he, ← mass_substitution a b hab ρ hr hn
      (fun z => kernel ((∫ y in Icc a b, ρ y) - z)) (kernel_meas.comp (by fun_prop))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := ρ) (μ := volume) (a := a) (b := x) (c := b)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        (hr.mono_set (Icc_subset_Icc le_rfl hx.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).mpr
        (hr.mono_set (Icc_subset_Icc hx.1 le_rfl)))
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hadd
    rw [pathMass, uIcc_of_ge hx.2, ← hadd, add_sub_cancel_left]

end Slab

end Matter
end

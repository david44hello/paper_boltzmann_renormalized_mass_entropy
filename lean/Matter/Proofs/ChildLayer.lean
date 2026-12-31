-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The two bounds on the distribution of the rescaled flight time. -/
theorem child_layer {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) (P : ℝ → ℝ≥0∞)
    (h0 : ∀ t > 0, P t ≤ 1)
    (h1 : ∀ t > 0, P t ≤ ENNReal.ofReal (2 / t))
    (h2 : ∀ t > 0, P t ≤ ENNReal.ofReal (4 / (m^2 * t^2))) :
    (∫⁻ t in Ioi 0, P t) ≤ ENNReal.ofReal (5 + 4 * Real.log (1/m)) := by
  set a : ℝ := 1 / m ^ 2 with ha_def
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have ha_ge : (1 : ℝ) ≤ a := by
    rw [ha_def, one_le_div hm2]
    nlinarith
  have ha_pos : (0 : ℝ) < a := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / m) := Real.log_nonneg ((one_le_div hm).2 hu)
  have hsplit : Ioi (0 : ℝ) = (Ioc 0 1 ∪ Ioc 1 a) ∪ Ioi a := by
    ext t
    simp only [mem_Ioi, mem_Ioc, mem_union]
    constructor
    · intro ht
      by_cases ht1 : t ≤ 1
      · exact Or.inl (Or.inl ⟨ht, ht1⟩)
      · by_cases hta : t ≤ a
        · exact Or.inl (Or.inr ⟨by linarith, hta⟩)
        · exact Or.inr (by linarith)
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ht) <;> linarith
  have hstep1 : (∫⁻ t in Ioi (0 : ℝ), P t) ≤
      (∫⁻ t in Ioc 0 1, P t) + (∫⁻ t in Ioc 1 a, P t) + (∫⁻ t in Ioi a, P t) := by
    rw [hsplit]
    calc ∫⁻ t in (Ioc 0 1 ∪ Ioc 1 a) ∪ Ioi a, P t
        ≤ (∫⁻ t in Ioc 0 1 ∪ Ioc 1 a, P t) + (∫⁻ t in Ioi a, P t) := lintegral_union_le ..
      _ ≤ ((∫⁻ t in Ioc 0 1, P t) + (∫⁻ t in Ioc 1 a, P t)) + (∫⁻ t in Ioi a, P t) :=
          add_le_add (lintegral_union_le ..) le_rfl
  have hI1 : (∫⁻ t in Ioc (0 : ℝ) 1, P t) ≤ ENNReal.ofReal 1 := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, P t
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => h0 t ht.1)
      _ = ENNReal.ofReal 1 := by
          rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hI2 : (∫⁻ t in Ioc 1 a, P t) ≤ ENNReal.ofReal (4 * Real.log (1 / m)) := by
    have hcont : ContinuousOn (fun t : ℝ => 2 / t) (Icc 1 a) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t ≠ 0; linarith [ht.1])
    have hint : IntegrableOn (fun t : ℝ => 2 / t) (Ioc 1 a) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 1 a)] fun t : ℝ => 2 / t :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        exact div_nonneg (by norm_num) ht_pos.le
    have h0_not_mem : (0 : ℝ) ∉ uIcc 1 a := by
      rw [uIcc_of_le ha_ge]
      intro h
      linarith [h.1]
    have hval : (∫ t in Ioc 1 a, (2 / t)) = 4 * Real.log (1 / m) := by
      calc (∫ t in Ioc 1 a, (2 / t))
          = ∫ t in Ioc 1 a, 2 * t⁻¹ := by simp_rw [div_eq_mul_inv]
        _ = 2 * ∫ t in Ioc 1 a, t⁻¹ := by rw [integral_const_mul]
        _ = 2 * ∫ t in (1 : ℝ)..a, t⁻¹ := by rw [intervalIntegral.integral_of_le ha_ge]
        _ = 2 * Real.log (a / 1) := by rw [integral_inv h0_not_mem]
        _ = 4 * Real.log (1 / m) := by
            rw [div_one, ha_def, ← one_div_pow, Real.log_pow]
            push_cast
            ring
    calc ∫⁻ t in Ioc 1 a, P t
        ≤ ∫⁻ t in Ioc 1 a, ENNReal.ofReal (2 / t) :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
            h1 t (by linarith [ht.1]))
      _ = ENNReal.ofReal (∫ t in Ioc 1 a, (2 / t)) :=
          (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      _ = ENNReal.ofReal (4 * Real.log (1 / m)) := by rw [hval]
  have hI3 : (∫⁻ t in Ioi a, P t) ≤ ENNReal.ofReal 4 := by
    have hlt : (-2 : ℝ) < -1 := by norm_num
    have hint : IntegrableOn (fun t : ℝ => (4 / m ^ 2) * t ^ (-2 : ℝ)) (Ioi a) volume :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hlt ha_pos) (4 / m ^ 2)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun t : ℝ => (4 / m ^ 2) * t ^ (-2 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht_pos : 0 < t := ha_pos.trans ht
        have h4m : 0 ≤ 4 / m ^ 2 := by positivity
        exact mul_nonneg h4m (Real.rpow_nonneg ht_pos.le _)
    have hval : (∫ t in Ioi a, (4 / m ^ 2) * t ^ (-2 : ℝ)) = 4 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt ha_pos]
      rw [show (-2 : ℝ) + 1 = -(1 : ℝ) by norm_num]
      rw [Real.rpow_neg ha_pos.le, Real.rpow_one, ha_def, one_div, inv_inv]
      simp only [div_neg, neg_neg, div_one]
      exact div_mul_cancel₀ 4 hm2.ne'
    calc ∫⁻ t in Ioi a, P t
        ≤ ∫⁻ t in Ioi a, ENNReal.ofReal ((4 / m ^ 2) * t ^ (-2 : ℝ)) :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
            have ht_pos : 0 < t := ha_pos.trans ht
            have heq : 4 / (m ^ 2 * t ^ 2) = (4 / m ^ 2) * t ^ (-2 : ℝ) := by
              have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
                rw [Real.rpow_neg ht_pos.le, ← Real.rpow_natCast]
                norm_num
              rw [hrpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
              ring
            rw [← heq]
            exact h2 t ht_pos)
      _ = ENNReal.ofReal (∫ t in Ioi a, (4 / m ^ 2) * t ^ (-2 : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      _ = ENNReal.ofReal 4 := by rw [hval]
  have h1_nn : (0 : ℝ) ≤ 1 := zero_le_one
  have h4_nn : (0 : ℝ) ≤ 4 := by norm_num
  have h4log_nn : 0 ≤ 4 * Real.log (1 / m) := by linarith
  have h14log_nn : 0 ≤ 1 + 4 * Real.log (1 / m) := by linarith
  calc ∫⁻ t in Ioi (0 : ℝ), P t
      ≤ (∫⁻ t in Ioc 0 1, P t) + (∫⁻ t in Ioc 1 a, P t) + (∫⁻ t in Ioi a, P t) := hstep1
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (4 * Real.log (1 / m)) + ENNReal.ofReal 4 :=
        add_le_add (add_le_add hI1 hI2) hI3
    _ = ENNReal.ofReal (1 + 4 * Real.log (1 / m)) + ENNReal.ofReal 4 := by
        rw [← ENNReal.ofReal_add h1_nn h4log_nn]
    _ = ENNReal.ofReal (1 + 4 * Real.log (1 / m) + 4) := by
        rw [← ENNReal.ofReal_add h14log_nn h4_nn]
    _ = ENNReal.ofReal (5 + 4 * Real.log (1 / m)) := by
        congr 1
        ring

end Matter
end

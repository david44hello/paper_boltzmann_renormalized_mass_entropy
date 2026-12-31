-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthCharge
public import Matter.Proofs.GrowthWeight

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

variable {μ : Measure V} [IsFiniteMeasure μ] {r R B δ : ℝ}

theorem freq_ident (μ : Measure V) :
    (∫⁻ v, ENNReal.ofReal (freq v) ∂μ) = collisionFrequency osc μ := by
  unfold collisionFrequency
  rw [← lintegral_indicator (measurableSet_singleton _).compl]
  apply lintegral_congr
  intro v
  by_cases h : v = 0
  · simp [h,freq]
  · simp [h,freq]

theorem freq_int (hy : collisionFrequency osc μ ≠ ⊤) : Integrable freq μ ∧
    (∫ v, freq v ∂μ) = (collisionFrequency osc μ).toReal := by
  have hn : 0 ≤ᵐ[μ] freq := ae_of_all _ freq_nn
  have hm : AEStronglyMeasurable freq μ := freq_meas.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hn hm, freq_ident]
  exact ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr
    (by rw [freq_ident]; exact lt_top_iff_ne_top.mpr hy)⟩,rfl⟩

private theorem loss_estimate (h : Isotropic μ) (hy : collisionFrequency osc μ ≠ ⊤)
    (hd : 0 ≤ δ) (hs : annulusMass μ R ≤ ENNReal.ofReal δ) (hr : 0 < r) (hrR : r ≤ R)
    (hB : 0 ≤ B) (w : V) :
    (∫ v in ({0} : Set V)ᶜ, min B (freq (v-w)*weight r w) ∂μ) ≤
      16 * ((collisionFrequency osc μ).toReal + freq w * δ) * weight r w := by
  by_cases hp : weight r w = 0
  · simp [hp, min_eq_right hB]
  have hw : w ≠ 0 := by intro he; exact hp (by rw [he,weight_zero])
  have hwR : ‖w‖ ≤ R := (le_of_not_ge fun hz => hp (weight_outer hr w hz)).trans hrR
  let S := ({0} : Set V)ᶜ
  have hb := off_freq_bound h hw hwR hs
  have hf : 16 * (collisionFrequency osc μ +
      ENNReal.ofReal (freq w) * ENNReal.ofReal δ) ≠ ⊤ := by finiteness
  have hl := ENNReal.toReal_mono hf hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hy (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal (freq_nn w)] at hl
  norm_num only [ENNReal.toReal_ofNat] at hl
  have hm : AEStronglyMeasurable (fun v => freq (v-w)) (μ.restrict S) :=
    (freq_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hn : 0 ≤ᵐ[μ.restrict S] (fun v => freq (v-w)) := ae_of_all _ fun _ => freq_nn _
  have hi : Integrable (fun v => freq (v-w)) (μ.restrict S) :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hf hb))⟩
  rw [← integral_eq_lintegral_of_nonneg_ae hn hm] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (weight_nn r w))
  rw [← integral_mul_const]
  have hi' := hi.mul_const (weight r w)
  exact integral_mono ((integrable_const (μ := μ.restrict S) B).inf hi') hi' fun v => min_le_right ..

theorem charge_lower (h : Isotropic μ) (hy : collisionFrequency osc μ ≠ ⊤)
    (hd : 0 ≤ δ) (hs : annulusMass μ R ≤ ENNReal.ofReal δ) (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ v w, |kernelTest osc (weight r) v w| ≤ B) (w : V) :
    μ.real {0} * kernelTest osc (weight r) w 0 -
      16 * ((collisionFrequency osc μ).toReal + freq w * δ) * weight r w ≤
        ∫ v, charge (weight r) B w v ∂μ := by
  have hi := (kernel_iterated_integrable (K := charge (weight r) B)
    (measure_ne_top μ univ) (charge_meas (weight_test hr) B)
    ⟨B,charge_bound (weight_nn r) hb⟩).2 w
  have hzero : charge (weight r) B w 0 = kernelTest osc (weight r) w 0 := by simp [charge]
  have he : (∫ v in ({0} : Set V)ᶜ, charge (weight r) B w v ∂μ) =
      -(∫ v in ({0} : Set V)ᶜ, min B (freq (v-w)*weight r w) ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_singleton (0:V)).compl] with v hv
    exact ite_eq_right (show v ≠ 0 from hv)
  have hl := loss_estimate h hy hd hs hr hrR ((abs_nonneg _).trans (hb w w)) w
  rw [← integral_add_compl (measurableSet_singleton (0 : V)) hi,
    integral_singleton, hzero, smul_eq_mul, he, ← sub_eq_add_neg]
  exact sub_le_sub_left hl _

end Growth

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverTime

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

def scaled (κ : Model) (f : Flow) (b : Bool) (p : ℝ × V) := current κ f b p.2 p.1 / (1 + f p.1 p.2)
def guardRate (κ : Model) (M : ℝ) (v : V) := (κ.c * major ‖v‖) * M

theorem guard_integrable (κ : Model) (M : ℝ) : LocallyIntegrable (guardRate κ M) := by
  have hi : LocallyIntegrable (fun v : V => ‖v‖ ^ (-(2:ℝ))) := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2) (by norm_num [V]) (by norm_num [V])
    · exact ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  rw [locallyIntegrable_iff] at hi ⊢
  intro K hK
  have ho : IntegrableOn (fun _ => (1:ℝ)) K := continuous_const.continuousOn.integrableOn_compact hK
  exact ((ho.add (hi K hK)).const_mul κ.c).mul_const M

theorem Solution.loss (h : Solution κ g J μ f) (ht : 0 ≤ t) (v : V) :
    rate κ f false t v = F f t v * ∫⁻ w, W κ w v ∂μ t := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hf : Measurable (F f t) := h.fm.of_uncurry_left
  have hw : Measurable (fun w => W κ w v) := (W_meas κ).of_uncurry_right
  have he : μ t = volume.withDensity (F f t) := (h.eq _ ht).symm
  rw [h.rate_eq,he,lintegral_withDensity_eq_lintegral_mul _ hf hw,
    ← lintegral_const_mul' (F f t v) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  simp only [piece,Bool.false_eq_true,↓reduceIte,lintegral_const,measure_univ,
    mul_one,Pi.mul_apply,W_same κ (norm_sub_rev w v)]
  ac_rfl

theorem Solution.loss_bound (h : Solution κ g J μ f) (ht : t ∈ Icc 0 T) {v : V} (hv : v ≠ 0) :
    scaled κ f false (t,v) ≤ guardRate κ (mass g + J T) v := by
  have := h.fin ht.1
  have hb := κ.rotate (h.weak.radial _ ht.1) hv
  have hc := κ.pos
  have hv' := major_nn (norm_nonneg v)
  have he := h.mass_bound ht
  have hn : 0 ≤ mass g + J T := ENNReal.toReal_nonneg.trans he
  have hle : (∫⁻ w, W κ w v ∂μ t) ≤ ENNReal.ofReal (guardRate κ (mass g + J T) v) := by
    refine hb.trans ?_
    rw [guardRate,ENNReal.ofReal_mul (mul_nonneg hc.le hv')]
    exact mul_le_mul_of_nonneg_left ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hn).mpr he)
      (by positivity)
  have hlt := (ENNReal.le_ofReal_iff_toReal_le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) (show 0 ≤ guardRate κ (mass g + J T) v by
      unfold guardRate; positivity)).mp hle
  change (rate κ f false t v).toReal / (1 + f t v) ≤ _
  rw [h.loss ht.1,ENNReal.toReal_mul,F,ENNReal.toReal_ofReal (h.nn _ _)]
  have h0 := h.nn t v
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hlt h0).trans (by
    rw [mul_comm (f t v)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (ENNReal.toReal_nonneg.trans hlt))

end Recover

end Matter
end

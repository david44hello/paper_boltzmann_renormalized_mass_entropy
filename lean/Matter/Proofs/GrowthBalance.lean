-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthLoss
public import Matter.Proofs.GrowthDrift

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

variable {d : Data} {μ : Measure V} [IsFiniteMeasure μ] {r R : ℝ}

theorem weight_int (hr : 0 < r) (μ : Measure V) [IsFiniteMeasure μ] :
    Integrable (weight r) μ := by
  refine (integrable_const (r ^ (-3:ℝ))).mono'
    (weight_smooth _).continuous.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nn _ _)]
  exact weight_max hr v

def cost (d : Data) (μ : Measure V) : ℝ≥0∞ :=
  ENNReal.ofReal (16 + 2*d.m) * collisionFrequency osc μ

theorem cost_eval (d : Data) (μ : Measure V) : (cost d μ).toReal =
    (16 + 2*d.m) * (collisionFrequency osc μ).toReal := by
  have hm := d.hm
  rw [cost, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Proposition 2.5, differential estimate at a fixed time.
Splitting the two loss terms avoids any condition on equal speeds. -/
theorem rate_bound (hr : Good d r) (hR : r ≤ R) (h : Isotropic μ)
    (hm : μ.real univ ≤ d.m) (hk : d.κ ≤ μ.real {0})
    (hf : ENNReal.ofReal d.b ≤ μ (band d.h d.H))
    (hs : annulusMass μ R ≤ ENNReal.ofReal (d.κ/512))
    (hy : collisionFrequency osc μ ≠ ⊤) :
    (d.rate r - (cost d μ).toReal) * (1 + ∫ w, weight r w ∂μ) ≤
      1/2 * weakRate osc (weight r) μ := by
  let Y := (collisionFrequency osc μ).toReal
  have hreg := weight_test hr.pos
  obtain ⟨B,hB⟩ := kernel_bounded oscillating_hyp hreg
  have hμ : μ.real {0} ≤ d.m :=
    (measureReal_mono (subset_univ _)).trans hm
  have hδ : 0 ≤ d.κ/512 := div_nonneg d.hk.le (by norm_num)
  let seed := (band d.h d.H).indicator (fun _ => d.seed/r)
  let T := charge (weight r) B
  have ht := (kernel_iterated_integrable (K := T) (measure_ne_top μ univ)
    (charge_meas hreg B) ⟨B,charge_bound (weight_nn _) hB⟩).1
  have hw := (weight_int hr.pos μ).const_mul (d.rate r - 16 * Y)
  have hseed : Integrable seed μ := (integrable_const _).indicator (band_meas ..)
  have hc := (freq_int hy).1.const_mul (2*d.m)
  have hpoint (w : V) : (d.rate r - 16 * Y)*weight r w + seed w -
      2*d.m*freq w - d.rate r ≤ ∫ v, T w v ∂μ := by
    have h1 := atom_drift hr hk hμ w
    have h2 := charge_lower h hy hδ hs hr.pos hR hB w
    unfold Y seed T
    linarith only [h1,h2]
  have hi : (∫ w, (d.rate r - 16 * Y)*weight r w + seed w - 2*d.m*freq w -
      d.rate r ∂μ) ≤ (1/2:ℝ) * weakRate osc (weight r) μ := by
    refine le_trans ?_ (charge_balance hreg (weight_nn _) (weight_zero _) hB)
    exact integral_mono (((hw.add hseed).sub hc).sub (integrable_const _)) ht hpoint
  have hws : Integrable (fun w => (d.rate r - 16 * Y)*weight r w + seed w) μ := hw.add hseed
  have hwc : Integrable (fun w => (d.rate r - 16 * Y)*weight r w + seed w - 2*d.m*freq w) μ :=
    hws.sub hc
  rw [integral_sub hwc (integrable_const _), integral_sub hws hc, integral_add hw hseed, integral_const_mul, integral_const_mul,
    (freq_int hy).2, integral_const, smul_eq_mul] at hi
  have hse : (∫ w, seed w ∂μ) = μ.real (band d.h d.H) * (d.seed/r) := by
    unfold seed
    rw [integral_indicator (band_meas ..),setIntegral_const,smul_eq_mul]
  rw [hse] at hi
  have hs' := (seed_rate hr).trans (mul_le_mul_of_nonneg_right
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hf)
      (div_pos d.seed_pos hr.pos).le)
  change d.rate r * (1 + d.m) ≤ μ.real (band d.h d.H) * (d.seed/r) at hs'
  have ht' := mul_le_mul_of_nonneg_right hm hr.rate_pos.le
  have hn : 0 ≤ ∫ w, weight r w ∂μ := integral_nonneg (weight_nn _)
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  rw [cost_eval]
  change (d.rate r - (16+2*d.m) * Y) * _ ≤ _
  change (d.rate r - 16 * Y) * _ + _ - 2*d.m*Y - _ ≤ _ at hi
  linarith only [hi, hs',ht', hY, mul_nonneg (mul_nonneg d.hm hY) hn]

end Growth

end Matter
end

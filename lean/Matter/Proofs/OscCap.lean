-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.AngularCap
public import Matter.Proofs.LowerObs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Frequency at nonzero separation. Diagonal terms do not enter the weak equation. -/
def freq (v : V) : ℝ := if v = 0 then 0 else osc ‖v‖

theorem freq_nn (v : V) : 0 ≤ freq v := by
  unfold freq
  split
  · exact le_rfl
  · rename_i h
    exact (oscillating_hyp.positive _ (norm_pos_iff.mpr h)).le

theorem freq_meas : Measurable freq := by
  unfold freq osc
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const

theorem freq_pos {v : V} (h : v ≠ 0) : freq v = osc ‖v‖ := ite_eq_right h

private theorem freq_tail_radius {x r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hxr : x ≤ 2*r) (ht : 4 < t) (h : t * osc r < osc x) :
    x ≤ r * t ^ (-(2/3:ℝ)) := by
  have ho := oscillating_hyp.positive _ hr
  have ht0 : 0 < t := by linarith
  have hxr' : x ≤ r := by
    by_contra! hlt
    have hi := (osc_power_bounds hr hlt.le).2
    rw [Real.rpow_neg hx.le, Real.rpow_neg hr.le] at hi
    have hb : (x/r) ^ (3/2:ℝ) ≤ 4 :=
      calc
        _ ≤ (2 : ℝ) ^ (3/2:ℝ) := Real.rpow_le_rpow (by positivity)
          ((div_le_iff₀ hr).mpr hxr) (by norm_num)
        _ ≤ (2:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have h1 : osc x ≤ (x/r) ^ (3/2:ℝ) * osc r := by
      rw [Real.div_rpow hx.le hr.le, div_eq_mul_inv, mul_assoc]
      exact (inv_mul_le_iff₀ (by positivity : 0 < x ^ (3/2:ℝ))).mp hi
    exact (not_lt_of_ge (h1.trans (mul_le_mul_of_nonneg_right (hb.trans ht.le) ho.le))) h
  have hi := (osc_power_bounds hx hxr').1
  have h2 : x ^ (3/2:ℝ) * t ≤ r ^ (3/2:ℝ) := by
    apply le_of_mul_le_mul_right _ ho
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans hi
  rw [← Real.rpow_le_rpow_iff hx.le (by positivity : 0 ≤ r * t ^ (-(2/3:ℝ)))
    (by norm_num : (0:ℝ) < 3/2), Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul ht0.le,
    show -(2/3:ℝ)*(3/2) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (le_div_iff₀ ht0).mpr h2

theorem sphere_radius (σ : Direction) : ‖σ.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using σ.property

theorem scaled_radius {r : ℝ} (hr : 0 < r) (σ : Direction) : ‖r • σ.val‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_radius, mul_one]

private theorem relative_cap (v : V) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    angular {σ : Direction | ‖v - r • σ.val‖ ≤ max ‖v‖ r * a} ≤
      ENNReal.ofReal (4*a^2) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  by_cases h : 1/2 ≤ a
  · exact prob_le_one.trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith))
  let m := max ‖v‖ r
  have hm : 0 < m := hr.trans_le (le_max_right ..)
  by_cases hc : m ≤ 2*r
  · have hd (σ τ : Direction) : ‖(v - r • σ.val) - (v - r • τ.val)‖ =
        r * ‖σ.val - τ.val‖ := by
      rw [sub_sub_sub_cancel_left, norm_sub_rev, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
    apply (image_cap (F := fun σ => v - r • σ.val) (mul_nonneg hm.le ha) hr hd).trans
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by positivity : 0 < r^2), mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hm.le hc 2) (sq_nonneg a)]
  · have he : {σ : Direction | ‖v - r • σ.val‖ ≤ m * a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      change ‖v - r • σ.val‖ ≤ m * a at hσ
      have h₁ := norm_sub_norm_le v (r • σ.val)
      rw [scaled_radius hr] at h₁
      have h₂ : m ≤ ‖v‖ ∨ m ≤ r := le_max_iff.mp (le_refl m)
      rcases h₂ with h₂ | h₂ <;> nlinarith
    rw [he, measure_empty]
    exact bot_le

theorem osc_cap (v : V) {r t : ℝ} (hr : 0 < r) (ht : 4 < t) :
    angular {σ : Direction | t < freq (v - r • σ.val) / osc (max ‖v‖ r)} ≤
      ENNReal.ofReal (4*t ^ (-(4/3:ℝ))) := by
  have hm := hr.trans_le (le_max_right ‖v‖ r)
  have ht' : 0 < t := by linarith
  have hpow : (t ^ (-(2/3:ℝ)))^2 = t ^ (-(4/3:ℝ)) := by
    rw [← Real.rpow_mul_natCast ht'.le] <;> norm_num
  rw [← hpow]
  refine (measure_mono ?_).trans (relative_cap v hr (by positivity : 0 ≤ t ^ (-(2/3:ℝ))))
  intro σ h
  have hh := (lt_div_iff₀ (oscillating_hyp.positive _ hm)).mp h
  by_cases hv : v - r • σ.val = 0
  · simp only [mem_ofPred_eq, hv, norm_zero]
    positivity
  rw [freq_pos hv] at hh
  apply freq_tail_radius (norm_pos_iff.mpr hv) hm _ ht hh
  have htri := norm_sub_le v (r • σ.val)
  rw [scaled_radius hr] at htri
  linarith [le_max_left ‖v‖ r, le_max_right ‖v‖ r]

end Matter
end

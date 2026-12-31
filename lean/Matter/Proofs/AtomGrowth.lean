-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Exponential amplification at arbitrarily small scales contradicts the mass bound. -/
theorem growth_impossible {c α K B : ℝ} (hc : 0 < c) (ha : 0 < α)
    (h : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      c * r ^ (-α) - B ≤ Real.log (1 + K * r ^ (-3 : ℝ))) (hK : 0 ≤ K) : False := by
  have hhalf : 0 < α / 2 := by positivity
  have hp (β : ℝ) (hb : 0 < β) :
      Tendsto (fun r : ℝ => r ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => r ^ β) :=
      continuous_id.rpow_const (fun _ => Or.inr hb.le)
    have ht : Tendsto (fun r : ℝ => r ^ β) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hb.ne'] using hcont.tendsto 0
    exact ht.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ =>
      (α / 2 * (Real.log (1 + K) + B)) * r ^ α + 3 * r ^ (α / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hp α ha).const_mul (α / 2 * (Real.log (1 + K) + B))).add
        ((hp (α / 2) hhalf).const_mul 3)
  have hsmall : {r : ℝ |
      (α / 2 * (Real.log (1 + K) + B)) * r ^ α + 3 * r ^ (α / 2) < α / 2 * c}
      ∈ 𝓝[>] (0 : ℝ) :=
    hlim.eventually (show ∀ᶠ x in 𝓝 (0 : ℝ), x < α / 2 * c from
      Iio_mem_nhds (mul_pos hhalf hc))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  obtain ⟨r, hr, hrδ, hbound⟩ := h (min δ 1) (lt_min hδ zero_lt_one)
  obtain ⟨hrδ', hr1⟩ := lt_min_iff.mp hrδ
  have hsmallr :
      (α / 2 * (Real.log (1 + K) + B)) * r ^ α + 3 * r ^ (α / 2) < α / 2 * c :=
    hsub ⟨hr, hrδ'⟩
  have hpos : 0 < r ^ (-3 : ℝ) := Real.rpow_pos_of_pos hr _
  have hpow : 1 ≤ r ^ (-3 : ℝ) := by
    by_contra! hlt
    have hneg := Real.log_neg hpos hlt
    rw [Real.log_rpow hr] at hneg
    linarith [Real.log_neg hr hr1]
  have hlog_bound : Real.log (1 + K * r ^ (-3 : ℝ)) ≤
      Real.log (1 + K) - 3 * Real.log r := by
    calc
      _ ≤ Real.log ((1 + K) * r ^ (-3 : ℝ)) := by
        apply Real.log_le_log (by positivity)
        rw [add_mul, one_mul]
        linarith only [hpow]
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_rpow hr]
        ring
  have hmul := mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add.mp (hbound.trans hlog_bound))
    (Real.rpow_pos_of_pos hr α).le
  rw [mul_assoc c, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, mul_one] at hmul
  have haux := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hr (-(α / 2)))
  rw [Real.log_rpow hr] at haux
  have haux' := mul_le_mul_of_nonneg_right
    (haux.trans (sub_le_self _ zero_le_one))
    (Real.rpow_pos_of_pos hr α).le
  rw [← Real.rpow_add hr, show -(α / 2) + α = α / 2 by ring] at haux'
  have hscaled := mul_le_mul_of_nonneg_left hmul hhalf.le
  linarith only [hscaled, haux', hsmallr]
end Matter
end

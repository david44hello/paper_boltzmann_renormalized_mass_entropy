-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.OscSmall
public import Matter.Proofs.OscSlope

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem oscillating_hyp : OscHyp osc (3/2) (1/2) := by
  obtain ⟨hc, hp, hb, hl, hu⟩ := osc_shape
  refine ⟨by norm_num, by norm_num, hc, hp, ⟨1, ?_⟩, hl, hu, ?_, osc_large⟩
  · intro r hr
    exact (hb r hr).le
  · intro δ hδ
    obtain ⟨r, hr, hrδ, heq⟩ := osc_small δ hδ
    exact ⟨r, hr, hrδ, by rwa [heq]⟩

private lemma sq_ratio_le_rpow_ratio {x y a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (ha : a < 2) :
    x^2 / y^2 ≤ x ^ a / y ^ a := by
  calc
    x^2 / y^2 = (x / y)^2 := (div_pow x y 2).symm
    _ = (x / y) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (x / y) ^ a :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy)
        ((div_le_one hy).2 hxy) (by simpa using ha.le)
    _ = x ^ a / y ^ a := by rw [Real.div_rpow hx.le hy.le]

theorem weighted_ratio {A : ℝ → ℝ} {a α r z : ℝ} (h : OscHyp A a α)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    min (r^2/z^2) (z^2/r^2) * A z ≤ A r := by
  have hr0 : 0 < r := hr.1
  have hz0 : 0 < z := hz.1
  have hAz : 0 < A z := h.positive z hz0
  have hrp : 0 < r ^ a := Real.rpow_pos_of_pos hr0 a
  rcases le_total r z with hrz | hzr
  · have hu : z ^ (-a) * A z ≤ r ^ (-a) * A r := h.upper hr hz hrz
    rw [Real.rpow_neg hz0.le, Real.rpow_neg hr0.le] at hu
    calc
      min (r^2/z^2) (z^2/r^2) * A z ≤ (r ^ a / z ^ a) * A z :=
        mul_le_mul_of_nonneg_right
          ((min_le_left _ _).trans
            (sq_ratio_le_rpow_ratio hr0 hz0 hrz h.exponent.2)) hAz.le
      _ = r ^ a * ((z ^ a)⁻¹ * A z) := by
        rw [div_eq_mul_inv, mul_assoc]
      _ ≤ r ^ a * ((r ^ a)⁻¹ * A r) :=
        mul_le_mul_of_nonneg_left hu hrp.le
      _ = A r := by rw [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul]
  · have hl : z ^ a * A z ≤ r ^ a * A r := h.lower hz hr hzr
    calc
      min (r^2/z^2) (z^2/r^2) * A z ≤ (z ^ a / r ^ a) * A z :=
        mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans
            (sq_ratio_le_rpow_ratio hz0 hr0 hzr h.exponent.2)) hAz.le
      _ = (z ^ a * A z) / r ^ a := by ring
      _ ≤ A r := by
        apply (div_le_iff₀ hrp).2
        rw [mul_comm (A r)]
        exact hl

theorem troughs_sequence {A : ℝ → ℝ} {a α : ℝ} (h : OscHyp A a α) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioc (0:ℝ) 1) ∧ Tendsto r atTop (𝓝[>] 0) ∧
      Tendsto (fun n => A (r n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 / ((n : ℝ) + 1) ∧
      A r < 1 / ((n : ℝ) + 1) := by
    intro n
    exact h.troughs _ (by positivity)
  choose r hr hrlt hAlt using ht
  refine ⟨r, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hr n, (hrlt n).le.trans ?_⟩
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · exact squeeze_zero (fun n => (hr n).le) (fun n => (hrlt n).le) hd
    · exact Eventually.of_forall (fun n => show r n ∈ Ioi (0 : ℝ) from hr n)
  · exact squeeze_zero (fun n => (h.positive _ (hr n)).le)
      (fun n => (hAlt n).le) hd

end Matter
end

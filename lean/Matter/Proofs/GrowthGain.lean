-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthAngle

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth
variable {r : ℝ} {w : V}

private theorem child_lower (hr : 0 < r) (σ : Direction) {b : ℝ} (hb : 0 ≤ b)
    (hs : b * ‖w‖ ≤ ‖left w 0 σ‖ + ‖right w 0 σ‖) :
    b * weight r w - 2 ≤ children r w σ := by
  have ht := conservation_energy w 0 σ
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
  have hl : ‖left w 0 σ‖ ≤ ‖w‖ := by
    nlinarith [sq_nonneg ‖right w 0 σ‖,norm_nonneg w]
  have hu : ‖right w 0 σ‖ ≤ ‖w‖ := by
    nlinarith [sq_nonneg ‖left w 0 σ‖,norm_nonneg w]
  have h0 := (cut_range r w).1
  have h1 := weight_lower hr _ (show cut r w ∈ Icc 0 (cut r (left w 0 σ))
    from ⟨h0, cut_anti hl _⟩)
  have h2 := weight_lower hr _ (show cut r w ∈ Icc 0 (cut r (right w 0 σ))
    from ⟨h0, cut_anti hu _⟩)
  have h3 := mul_le_mul_of_nonneg_left (weight_upper hr w) hb
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
    (by positivity : 0 ≤ r^4)) h0
  unfold children
  simp only [div_eq_mul_inv] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

theorem atom_gain (hr : 0 < r) (w : V) :
    freq w * (weight r w / 16 - 2) ≤ kernelTest osc (weight r) w 0 := by
  by_cases hw : w = 0
  · simp [hw,freq,kernelTest]
  have hbase (σ) : weight r w - 2 ≤ children r w σ := by
    rw [← one_mul (weight r w)]
    apply child_lower hr σ zero_le_one
    have ht := conservation_energy w 0 σ
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
    nlinarith [norm_nonneg w, norm_nonneg (left w 0 σ),norm_nonneg (right w 0 σ)]
  have hmid (σ) (hs : project w σ ∈ Icc (-(1/2) : ℝ) (1/2)) :
      weight r w - 2 + weight r w/8 ≤ children r w σ := by
    rw [show weight r w - 2 + weight r w/8 = 9/8 * weight r w - 2 by ring]
    apply child_lower hr σ (by norm_num)
    have ht := conservation_energy w 0 σ
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
    have he := right_sq hw σ
    have hl := mul_le_mul_of_nonneg_left hs.1 (sq_nonneg ‖w‖)
    have hu := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg ‖w‖)
    have hx : ‖w‖/2 ≤ ‖left w 0 σ‖ := by
      nlinarith only [ht, he, hl, norm_nonneg (left w 0 σ)]
    have hy : ‖w‖/2 ≤ ‖right w 0 σ‖ := by
      nlinarith only [he, hu, norm_nonneg (right w 0 σ)]
    nlinarith only [ht,hx,hy,norm_nonneg w,
      mul_le_mul hx hy (half_pos (norm_pos_iff.mpr hw)).le (norm_nonneg _)]
  have hi := band_average hw hr (by norm_num : (-1:ℝ) < -(1/2)) (by norm_num : (1/2:ℝ) < 1)
    (by norm_num) hbase hmid
  rw [freq_pos hw,kernelTest,ite_eq_right hw,sub_zero w,weight_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (oscillating_hyp.positive _ (norm_pos_iff.mpr hw)).le
  unfold children at hi
  linarith only [hi]

end Growth

end Matter
end

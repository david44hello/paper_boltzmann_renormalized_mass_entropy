-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem child_angle_scalar {ε a r x y : ℝ}
    (he : |ε| = 1) (ha : 0 < a) (hr : 0 ≤ r)
    (hf : a ^ 2 ≤ 2 * r ^ 2) (hu : r ≤ a)
    (hs : (2 * r) ^ 2 = a ^ 2 - 2 * (a * ε * x) + a ^ 2)
    (hy : 2 * y = a * ε - x) :
    y / r ∈ goodAngles ε ∧
      x / a = angleChange ε (y / r) ∧
      r ≤ a ∧ a ≤ 2 * r := by
  have hl : a ≤ 2 * r := by
    by_contra! h
    have hp : 0 < (a - 2 * r) * (a + 2 * r) :=
      mul_pos (sub_pos.mpr h) (by linarith)
    nlinarith [sq_nonneg r]
  have hr' : 0 < r := by linarith
  have he2 : ε ^ 2 = 1 := by
    rw [← sq_abs, he, one_pow]
  have hid : ε * (y / r) = r / a := by
    rw [← mul_div_assoc, div_eq_div_iff hr'.ne' ha.ne']
    linear_combination (a * ε / 2) * hy - (1 / 4) * hs + (a ^ 2 / 2) * he2
  have hsq : (y / r) ^ 2 = (r / a) ^ 2 := by
    rw [← hid, mul_pow, he2, one_mul]
  have hangle : ε * (x / a) = 1 - 2 * (r / a) ^ 2 := by
    field_simp
    linarith only [hs]
  refine ⟨?_, ?_, hu, hl⟩
  · change |y / r| ≤ 1 ∧ 1 / 2 ≤ ε * (y / r)
    constructor
    · calc
        |y / r| = |ε * (y / r)| := by rw [abs_mul, he, one_mul]
        _ = r / a := by rw [hid, abs_of_nonneg (div_nonneg hr ha.le)]
        _ ≤ 1 := by rw [div_le_iff₀ ha, one_mul]; exact hu
    · rw [hid, le_div_iff₀ ha]
      linarith
  · rw [angleChange, hsq, ← hangle, ← mul_assoc, ← sq, he2, one_mul]

theorem child_angle {ε : ℝ} (he : ε = 1 ∨ ε = -1) {v w : V} {σ : Direction}
    (hne : w ≠ v) (hf : far ε v w σ) :
    let z := child ε v w σ - v
    project z σ ∈ goodAngles ε ∧
      project (v-w) σ = angleChange ε (project z σ) ∧
      ‖z‖ ≤ ‖v-w‖ ∧ ‖v-w‖ ≤ 2*‖z‖ := by
  let z := child ε v w σ - v
  have ha : 0 < ‖v - w‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have heabs : |ε| = 1 := by
    rcases he with h | h <;> simp [h]
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hz : (2 : ℝ) • z = (‖v - w‖ * ε) • σ.val - (v - w) := by
    dsimp only [z, child]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul, two_smul, ← smul_smul]
    abel
  have hnorm : ‖(‖v - w‖ * ε) • σ.val‖ = ‖v - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.le,
      heabs, hσ, mul_one, mul_one]
  have hn : 2 * ‖z‖ = ‖(‖v - w‖ * ε) • σ.val - (v - w)‖ := by
    rw [← hz, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu : ‖z‖ ≤ ‖v - w‖ := by
    have ht := norm_sub_le ((‖v - w‖ * ε) • σ.val) (v - w)
    rw [← hn, hnorm] at ht
    linarith
  have hs : (2 * ‖z‖) ^ 2 =
      ‖v - w‖ ^ 2 - 2 * (‖v - w‖ * ε * inner ℝ (v - w) σ.val) +
        ‖v - w‖ ^ 2 := by
    rw [hn, norm_sub_sq_real, hnorm, real_inner_smul_left, real_inner_comm]
  have hy : 2 * inner ℝ z σ.val =
      ‖v - w‖ * ε - inner ℝ (v - w) σ.val := by
    rw [← real_inner_smul_left, hz, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hσ, one_pow, mul_one]
  change ‖v - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 at hf
  exact child_angle_scalar heabs ha (norm_nonneg z) hf hu hs hy

end Matter
end

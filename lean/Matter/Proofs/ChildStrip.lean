-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.AngularCap

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem child_strip {v w : V} (h : 0 < ‖v-w‖) {t : ℝ} (ht : 0 < t) :
    angular {σ : Direction | |(left v w σ) 0| ≤ ‖v-w‖ / t} ≤ ENNReal.ofReal (2 / t) := by
  let e : V := EuclideanSpace.single 0 1
  have hn : ‖e‖ = 1 := by simp [e]
  have hne : e ≠ 0 := norm_pos_iff.mp (hn.symm ▸ zero_lt_one : 0 < ‖e‖)
  have hm := angular_marginal e hne
  have hep : (fun σ : Direction => inner ℝ e σ.val / ‖e‖) = fun σ => σ.val 0 := by
    funext σ
    rw [hn, div_one]
    simp [e, EuclideanSpace.inner_single_left]
  rw [hep] at hm
  let d := -(v 0 + w 0) / ‖v-w‖
  let s := Icc (d - 2/t) (d + 2/t)
  have hf : Measurable (fun σ : Direction => σ.val 0) := by fun_prop
  have hs : MeasurableSet s := measurableSet_Icc
  calc
    _ ≤ angular ((fun σ : Direction => σ.val 0) ⁻¹' s) := by
      apply measure_mono
      intro σ hσ
      change |(left v w σ) 0| ≤ ‖v-w‖ / t at hσ
      change d - 2/t ≤ σ.val 0 ∧ σ.val 0 ≤ d + 2/t
      rw [abs_le] at hσ
      simp only [left,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] at hσ
      unfold d
      constructor <;> field_simp at hσ ⊢ <;> linarith
    _ = (Measure.map (fun σ : Direction => σ.val 0) angular) s := by
      rw [Measure.map_apply hf hs]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume s := by
      rw [hm, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
      exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)
    _ = _ := by
      unfold s
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      ring

end Matter
end

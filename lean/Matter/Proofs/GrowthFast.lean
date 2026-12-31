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

private theorem window_hit (hr : 0 < r) (hu : r ≤ 1/2) (hw : w ≠ 0)
    (σ : Direction) (h : project w σ ∈ Icc (1-4*(r^2/(8*‖w‖^2))) (1-r^2/(8*‖w‖^2))) :
    0 + 1/(8*r^3) ≤ children r w σ := by
  have hp := norm_pos_iff.mpr hw
  have he := right_sq hw σ
  have h₁ := (div_le_iff₀ (by positivity : 0 < 8*‖w‖^2)).mp
    (show r^2 / (8*‖w‖^2) ≤ 1 - project w σ by linarith only [h.2])
  have h₂ := (le_div_iff₀ (by positivity : 0 < 8*‖w‖^2)).mp
    (show 1 - project w σ ≤ (4*r^2) / (8*‖w‖^2) by
      rw [mul_div_assoc]; linarith only [h.1])
  have hl : r/4 ≤ ‖right w 0 σ‖ := by
    nlinarith only [he,h₁,norm_nonneg (right w 0 σ)]
  have hs : ‖right w 0 σ‖ ≤ r/2 := by nlinarith only [hr,he,h₂]
  have hb := weight_lower hr (right w 0 σ)
    (show (1:ℝ) ∈ Icc 0 (cut r (right w 0 σ)) by rw [cut_inner hr _ hs]; exact ⟨zero_le_one,le_rfl⟩)
  unfold children
  rw [zero_add]
  refine le_add_of_nonneg_of_le (weight_nn _ _) (le_trans ?_ hb)
  have hp3 := pow_le_pow_left₀ hr.le hu 3
  field_simp
  nlinarith only [hl,mul_le_mul_of_nonneg_left hp3 hr.le]

theorem fast_hit (hr : 0 < r) (hu : r ≤ 1/2) (hw : r ≤ ‖w‖) :
    1 / (64 * ‖w‖^2 * r) ≤ ∫ σ, children r w σ ∂angular := by
  have hp := hr.trans_le hw
  let d := r^2/(8*‖w‖^2)
  have hd : 0 < d := by unfold d; positivity
  have he : d ≤ 1/8 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hr.le hw 2]
  have h := band_average (norm_pos_iff.mp hp) hr (show -1 < 1-4*d by linarith)
    (show 1-d < 1 by linarith) (by linarith)
    (fun _ => add_nonneg (weight_nn _ _) (weight_nn _ _))
    (window_hit hr hu (norm_pos_iff.mp hp))
  refine le_trans ?_ h
  unfold d
  field_simp
  nlinarith

def band (h H : ℝ) : Set V := {v | ‖v‖^2 ∈ Icc h H}

theorem band_meas (h H : ℝ) : MeasurableSet (band h H) :=
  measurableSet_Icc.preimage (by fun_prop : Measurable (fun v : V => ‖v‖^2))

theorem band_positive {h H : ℝ} (hh : 0 < h) (hH : h < H) :
    ∃ a : ℝ, 0 < a ∧ ∀ w ∈ band h H, a ≤ freq w := by
  have hlo := Real.sqrt_pos.mpr hh
  have hle := Real.sqrt_le_sqrt hH.le
  have hsub : Icc (Real.sqrt h) (Real.sqrt H) ⊆ Ioi (0 : ℝ) :=
    fun _ hx => hlo.trans_le hx.1
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle)
    (oscillating_hyp.continuous.mono hsub)
  refine ⟨osc x,oscillating_hyp.positive _ (hsub hx),?_⟩
  intro w hw
  have ht : ‖w‖ ∈ Icc (Real.sqrt h) (Real.sqrt H) :=
    ⟨(Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hw.1⟩),Real.le_sqrt_of_sq_le hw.2⟩
  rw [freq_pos (norm_pos_iff.mp (hsub ht))]
  exact hm ht

theorem fast_gain {h H a : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : r ≤ 1/2) (hh : r^2 ≤ h)
    (hw : w ∈ band h H) (hl : a ≤ freq w) :
    a / (64*H) / r ≤ kernelTest osc (weight r) w 0 := by
  have hw' : r ≤ ‖w‖ := by nlinarith only [hh,hw.1,norm_nonneg w]
  have hp := hr.trans_le hw'
  have hn := norm_pos_iff.mp hp
  have hH := (sq_pos_of_pos hp).trans_le hw.2
  rw [kernelTest,ite_eq_right hn,sub_zero w,weight_outer hr w hw',weight_zero,sub_zero,sub_zero,
    ← freq_pos hn]
  have hl' : 1/(64*H*r) ≤ 1/(64*‖w‖^2*r) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [hw.2]) hr.le)
  rw [show a / (64*H) / r = a * (1/(64*H*r)) by ring]
  exact mul_le_mul hl (hl'.trans (fast_hit hr hu hw')) (by positivity) (freq_nn _)

end Growth

end Matter
end

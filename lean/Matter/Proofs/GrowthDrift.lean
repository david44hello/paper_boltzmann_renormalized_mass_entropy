-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthGain
public import Matter.Proofs.GrowthFast

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

/-- Parameters shared by the interval of persistence. The lower bound
on the mass of the fast band is used only after integration. -/
structure Data where
  m : ℝ
  κ : ℝ
  h : ℝ
  H : ℝ
  a : ℝ
  b : ℝ
  hm : 0 ≤ m
  hk : 0 < κ
  hh : 0 < h
  hH : h < H
  ha : 0 < a
  hb : 0 < b
  lower : ∀ w ∈ band h H, a ≤ freq w

def Data.seed (d : Data) := d.κ * (d.a / (64*d.H))
def Data.c (d : Data) := min (d.κ/32) (d.seed * d.b / (1+d.m))

theorem Data.seed_pos (d : Data) : 0 < d.seed := by
  have := d.hh.trans d.hH
  have := d.hk
  have := d.ha
  unfold Data.seed
  positivity

theorem Data.c_pos (d : Data) : 0 < d.c := by
  have := d.hm
  have := d.hk
  have := d.hb
  have := d.seed_pos
  unfold Data.c
  positivity

def Data.rate (d : Data) (r : ℝ) := d.c * r ^ (-(1/2:ℝ))

structure Good (d : Data) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/2
  below : r^2 ≤ d.h
  high : ∀ x ∈ Icc (r^4) r, r ^ (-(1/2:ℝ)) ≤ osc x

variable {d : Data} {r : ℝ}

theorem Good.rate_pos (hr : Good d r) : 0 < d.rate r :=
  mul_pos d.c_pos (Real.rpow_pos_of_pos hr.pos _)

theorem seed_rate (hr : Good d r) :
    d.rate r * (1+d.m) ≤ d.b * (d.seed/r) := by
  have h1 := d.hm
  have h2 := d.seed_pos
  have h3 := d.hb
  have hc : d.c * (1+d.m) ≤ d.seed * d.b :=
    (le_div_iff₀ (by positivity : 0 < 1+d.m)).mp (min_le_right _ _)
  have he : r ^ (-(1/2:ℝ)) ≤ 1/r := by
    rw [one_div r, ← Real.rpow_neg_one r]
    exact Real.rpow_le_rpow_of_exponent_ge hr.pos (by linarith [hr.small])
      (by norm_num : (-1:ℝ) ≤ -(1/2))
  unfold Data.rate
  have ht := mul_le_mul hc he (Real.rpow_nonneg hr.pos.le _) (by positivity)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem inner_rate (hr : Good d r) (w : V) :
    d.rate r * (weight r w - 1) ≤ d.κ / 32 * freq w * weight r w := by
  have hk := d.hk
  have hn := freq_nn w
  have hp := weight_nn r w
  by_cases hw : weight r w ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos hr.rate_pos.le (sub_nonpos.mpr hw)).trans
      (by positivity)
  have hpos := hr.pos
  have hl : r^4 ≤ ‖w‖ := le_of_not_ge fun h =>
    hw ((weight_bound hpos w).trans ((div_le_one (by positivity)).mpr h))
  have hu : ‖w‖ ≤ r := le_of_not_ge fun h => hw (by rw [weight_outer hpos w h]; norm_num)
  have hh := hr.high _ ⟨hl,hu⟩
  rw [freq_pos (norm_pos_iff.mp ((by positivity : 0 < r^4).trans_le hl))]
  exact mul_le_mul (mul_le_mul (min_le_left ..) hh (by positivity) (by positivity))
    (sub_le_self _ zero_le_one) (sub_nonneg.mpr (le_of_not_ge hw))
    (mul_nonneg (by positivity) (oscillating_hyp.positive _
      ((by positivity : 0 < r^4).trans_le hl)).le)

theorem atom_drift (hr : Good d r) {M : ℝ} (hM : d.κ ≤ M) (hm : M ≤ d.m) (w : V) :
    d.rate r * (weight r w - 1) +
      (band d.h d.H).indicator (fun _ => d.seed/r) w -
      2*d.m*freq w + 16*(freq w * (d.κ/512))*weight r w ≤
        M * kernelTest osc (weight r) w 0 := by
  have hp := freq_nn w
  have hn := weight_nn r w
  have hk := d.hk
  have h0 := hk.le.trans hM
  by_cases hw : w ∈ band d.h d.H
  · rw [indicator_of_mem hw]
    have h := fast_gain d.ha hr.pos hr.small hr.below hw (d.lower w hw)
    have hu : r ≤ ‖w‖ := by nlinarith only [hr.below, hw.1, norm_nonneg w]
    rw [weight_outer hr.pos w hu]
    have hc := mul_le_mul hM h (div_nonneg (div_nonneg d.ha.le
      (mul_nonneg (by norm_num) (d.hh.trans d.hH).le)) hr.pos.le) h0
    have hz := mul_nonneg d.hm hp
    unfold Data.seed
    simp only [div_eq_mul_inv] at hc ⊢
    linarith only [hc,hz,hr.rate_pos]
  · rw [indicator_of_notMem hw]
    have h := mul_le_mul_of_nonneg_left (atom_gain hr.pos w) h0
    have hf := mul_le_mul_of_nonneg_right hm hp
    have ht := mul_le_mul_of_nonneg_right hM (mul_nonneg hp hn)
    linarith only [h,hf,ht,inner_rate hr w]

end Growth

end Matter
end

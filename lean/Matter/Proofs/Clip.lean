-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def clip (lo hi x : ℝ) := max lo (min hi x)

private theorem clip_pos {lo : ℝ} (hl : 0 < lo) (hi x : ℝ) :
    0 < clip lo hi x := by
  exact hl.trans_le (le_max_left _ _)

theorem clip_quotient {lo hi r s : ℝ} (hl : 0 < lo) (hh : lo ≤ hi)
    (hr : 0 < r) (hs : 0 ≤ s) :
    clip lo hi s / clip lo hi r ≤ max 1 (s / r) := by
  have hp := clip_pos hl hi r
  by_cases h : r ≤ hi ∧ lo ≤ s
  · have h₁ : clip lo hi s ≤ s := max_le h.2 (min_le_right _ _)
    have h₂ : r ≤ clip lo hi r :=
      le_trans (le_min h.1 le_rfl) (le_max_right _ _)
    exact ((div_le_div_iff₀ hp hr).2 (mul_le_mul h₁ h₂ hr.le hs)).trans
      (le_max_right _ _)
  · refine le_trans ((div_le_one hp).2 ?_) (le_max_left _ _)
    unfold clip
    rcases le_total r hi with hri | hir
    · have hsl : s < lo := lt_of_not_ge (fun hls => h ⟨hri, hls⟩)
      exact le_trans (max_le le_rfl ((min_le_right hi s).trans hsl.le))
        (le_max_left _ _)
    · exact le_trans (max_le hh (min_le_left _ _))
        (le_trans (le_min le_rfl hir) (le_max_right _ _))

private theorem log_clip_quotient_le {lo hi r s : ℝ}
    (hl : 0 < lo) (hh : lo ≤ hi) (hr : 0 < r) (hs : 0 ≤ s) :
    Real.log (clip lo hi s / clip lo hi r) ≤ s / r := by
  have hp := div_pos (clip_pos hl hi s) (clip_pos hl hi r)
  refine (Real.log_le_sub_one_of_pos hp).trans (sub_le_iff_le_add.mpr ?_)
  refine (clip_quotient hl hh hr hs).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_left (div_nonneg hs hr.le)
  · exact le_add_of_nonneg_right zero_le_one

private theorem log_clip_quotient_le_add {lo hi r s : ℝ}
    (hl : 0 < lo) (hh : lo ≤ hi) (hr : 0 < r) (hs : 0 < s) :
    Real.log (clip lo hi s / clip lo hi r) ≤ Real.log (s / r) + r / s := by
  have hp := div_pos (clip_pos hl hi s) (clip_pos hl hi r)
  refine (Real.log_le_log hp (clip_quotient hl hh hr hs.le)).trans ?_
  rcases le_total 1 (s / r) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (div_pos hr hs).le
  · rw [max_eq_left h, Real.log_one]
    have hu := Real.log_le_sub_one_of_pos (div_pos hr hs)
    rw [Real.log_div hr.ne' hs.ne'] at hu
    rw [Real.log_div hs.ne' hr.ne']
    linarith only [hu]

private theorem log_product_ratio {x y u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    Real.log (x * y / (u * v)) = Real.log (x / u) + Real.log (y / v) := by
  rw [Real.log_div (mul_pos hx hy).ne' (mul_pos hu hv).ne',
    Real.log_mul hx.ne' hy.ne', Real.log_mul hu.ne' hv.ne',
    Real.log_div hx.ne' hu.ne', Real.log_div hy.ne' hv.ne']
  ring

theorem clip_majorants {lo hi A a B b : ℝ} (hl : 0 < lo) (hh : lo ≤ hi)
    (hA : 0 < A) (ha : 0 < a) (hB : 0 ≤ B) (hb : 0 ≤ b) :
    let Y := clip lo hi A * clip lo hi a
    let Z := clip lo hi B * clip lo hi b
    max 0 (Real.log (Z/Y)) ≤ B/A + b/a ∧
    (0 < B → 0 < b →
      max 0 (Real.log (Y/Z)) ≤ max 0 (Real.log (A*a/(B*b))) + B/A + b/a) := by
  dsimp only
  have hCA := clip_pos hl hi A
  have hCa := clip_pos hl hi a
  have hCB := clip_pos hl hi B
  have hCb := clip_pos hl hi b
  have hBA := div_nonneg hB hA.le
  have hba := div_nonneg hb ha.le
  constructor
  · refine max_le (add_nonneg hBA hba) ?_
    rw [log_product_ratio hCB hCb hCA hCa]
    exact add_le_add (log_clip_quotient_le hl hh hA hB)
      (log_clip_quotient_le hl hh ha hb)
  · intro hB' hb'
    refine max_le (add_nonneg (add_nonneg (le_max_left _ _) hBA) hba) ?_
    rw [log_product_ratio hCA hCa hCB hCb, log_product_ratio hA ha hB' hb']
    have h₁ := log_clip_quotient_le_add hl hh hB' hA
    have h₂ := log_clip_quotient_le_add hl hh hb' ha
    have h₃ := le_max_right (0 : ℝ) (Real.log (A / B) + Real.log (a / b))
    linarith only [h₁, h₂, h₃]
end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def cutFormula (n : ℕ) (r : ℝ) :=
  let l := Real.exp (-(n:ℝ))
  let u := Real.exp n
  if r ≤ l then (1 - (n:ℝ)) * r
  else if r ≤ u then r * Real.log r + l
  else (1 + (n:ℝ)) * r - u + l

private theorem cutFormula_zero (n : ℕ) : cutFormula n 0 = 0 := by
  simp only [cutFormula, if_pos (Real.exp_pos (-(n : ℝ))).le, mul_zero]

theorem eta_formula_bounds (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    -max 0 (-(r * Real.log r)) ≤ cutFormula n r ∧
    |cutFormula n r| ≤ r + |r * Real.log r| := by
  by_cases hz : r = 0
  · subst r
    simp [cutFormula_zero]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlpos := Real.exp_pos (-(n : ℝ))
  have hlu : Real.exp (-(n : ℝ)) ≤ Real.exp (n : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hneg : -max 0 (-(r * Real.log r)) ≤ r * Real.log r := by
    simpa only [neg_neg] using
      neg_le_neg (le_max_right (0 : ℝ) (-(r * Real.log r)))
  have hzero : -max 0 (-(r * Real.log r)) ≤ 0 :=
    neg_nonpos.mpr (le_max_left _ _)
  have hb : -max 0 (-(r * Real.log r)) ≤ cutFormula n r ∧
      cutFormula n r ≤ r + |r * Real.log r| := by
    simp only [cutFormula]
    split_ifs with hl hu
    · have hlog : Real.log r ≤ -(n : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log hrpos hl
      constructor
      · nlinarith only [hneg, hr, mul_le_mul_of_nonneg_left hlog hr]
      · nlinarith only [mul_nonneg hn hr, abs_nonneg (r * Real.log r)]
    · constructor
      · exact hneg.trans (le_add_of_nonneg_right hlpos.le)
      · linarith only [lt_of_not_ge hl, le_abs_self (r * Real.log r)]
    · have hur : Real.exp (n : ℝ) < r := lt_of_not_ge hu
      have hlog : (n : ℝ) ≤ Real.log r := by
        simpa only [Real.log_exp] using
          Real.log_le_log (Real.exp_pos (n : ℝ)) hur.le
      constructor
      · nlinarith only [hzero, hur, hlpos, mul_nonneg hn hr]
      · nlinarith only [hlu, mul_le_mul_of_nonneg_left hlog hr,
          le_abs_self (r * Real.log r)]
  refine ⟨hb.1, abs_le.mpr ⟨?_, hb.2⟩⟩
  have hm : max 0 (-(r * Real.log r)) ≤ |r * Real.log r| :=
    max_le (abs_nonneg _) (neg_le_abs _)
  exact (neg_le_neg (hm.trans (le_add_of_nonneg_left hr))).trans hb.1

theorem eta_formula_limit (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => cutFormula n r) atTop (𝓝 (r * Real.log r)) := by
  by_cases hz : r = 0
  · subst r
    simp only [cutFormula_zero, zero_mul]
    exact tendsto_const_nhds
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hcast)
  have hu : Tendsto (fun n : ℕ => Real.exp (n : ℝ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hcast
  have hc : Tendsto (fun _ : ℕ => r * Real.log r) atTop
      (𝓝 (r * Real.log r)) := tendsto_const_nhds
  have hm : Tendsto (fun n : ℕ => r * Real.log r + Real.exp (-(n : ℝ)))
      atTop (𝓝 (r * Real.log r)) := by
    simpa only [add_zero] using hc.add hl
  apply hm.congr'
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < r :=
    hl.eventually (show ∀ᶠ x : ℝ in 𝓝 0, x < r from Iio_mem_nhds hrpos)
  have hlarge : ∀ᶠ n : ℕ in atTop, r ≤ Real.exp (n : ℝ) :=
    hu.eventually (eventually_ge_atTop r)
  filter_upwards [hsmall, hlarge] with n hn hn'
  simp only [cutFormula, if_neg (not_le.mpr hn), if_pos hn']

end Matter
end

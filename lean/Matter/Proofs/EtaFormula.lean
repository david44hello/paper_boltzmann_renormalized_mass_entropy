-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Clip
public import Matter.Regularization

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem eta_formula (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    let l := Real.exp (-(n:ℝ))
    let u := Real.exp n
    etaPrim n r =
      if r ≤ l then (1 - (n:ℝ)) * r
      else if r ≤ u then r * Real.log r + l
      else (1 + (n:ℝ)) * r - u + l := by
  intro l u
  have hl : 0 < l := Real.exp_pos _
  have hlu : l ≤ u :=
    Real.exp_le_exp.mpr (neg_le_self (Nat.cast_nonneg n))
  have hlogl : Real.log l = -(n : ℝ) := Real.log_exp _
  have hlogu : Real.log u = (n : ℝ) := Real.log_exp _
  have hslope (s : ℝ) :
      etaSlope n s = 1 + Real.log (max l (min u s)) := rfl
  have hc : Continuous (etaSlope n) := by
    have hclip : Continuous (fun s : ℝ => max l (min u s)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hpos (s : ℝ) : 0 < max l (min u s) :=
      hl.trans_le (le_max_left _ _)
    change Continuous (fun s : ℝ => 1 + Real.log (max l (min u s)))
    exact continuous_const.add (hclip.log fun s => (hpos s).ne')
  have hadd (a b : ℝ) :
      etaPrim n b = etaPrim n a + ∫ s in a..b, etaSlope n s := by
    unfold etaPrim
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)).symm
  have hlow (b : ℝ) (hb : 0 ≤ b) (hbl : b ≤ l) :
      etaPrim n b = (1 - (n : ℝ)) * b := by
    unfold etaPrim
    calc
      _ = (∫ _s in (0 : ℝ)..b, (1 - (n : ℝ))) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hb] at hs
        have hsl : min u s ≤ l :=
          (min_le_right u s).trans (hs.2.trans hbl)
        rw [hslope, max_eq_left hsl, hlogl, sub_eq_add_neg]
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  by_cases hrl : r ≤ l
  · rw [if_pos hrl]
    exact hlow r hr hrl
  rw [if_neg hrl]
  have hmid (b : ℝ) (hlb : l ≤ b) (hbu : b ≤ u) :
      etaPrim n b = b * Real.log b + l := by
    have hd : ∀ s ∈ uIcc l b,
        HasDerivAt (fun x : ℝ => x * Real.log x) (etaSlope n s) s := by
      intro s hs
      rw [uIcc_of_le hlb] at hs
      have hs0 : 0 < s := hl.trans_le hs.1
      rw [hslope, min_eq_right (hs.2.trans hbu), max_eq_right hs.1]
      simpa only [add_comm] using Real.hasDerivAt_mul_log hs0.ne'
    have hi : (∫ s in l..b, etaSlope n s) =
        b * Real.log b - l * Real.log l :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable l b)
    rw [hadd l b, hlow l hl.le le_rfl, hi, hlogl]
    ring
  by_cases hru : r ≤ u
  · rw [if_pos hru]
    exact hmid r (lt_of_not_ge hrl).le hru
  rw [if_neg hru]
  have hur : u ≤ r := (lt_of_not_ge hru).le
  have hhigh : (∫ s in u..r, etaSlope n s) =
      (r - u) * (1 + (n : ℝ)) := by
    calc
      _ = (∫ _s in u..r, (1 + (n : ℝ))) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hur] at hs
        rw [hslope, min_eq_left hs.1, max_eq_right hlu, hlogu]
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hadd u r, hmid u hlu le_rfl, hlogu, hhigh]
  ring

end Matter
end

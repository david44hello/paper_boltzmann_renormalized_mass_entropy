-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Clip
public import Matter.Regularization
public import Matter.EntropyInputs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem diss_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diss x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    rw [diss, if_neg hne] at h
    by_cases hz : x = 0 ∨ y = 0
    · rw [if_pos hz] at h
      exact ENNReal.top_ne_zero h
    rw [if_neg hz] at h
    have hx' : 0 < x :=
      lt_of_le_of_ne hx (fun e => hz (Or.inl e.symm))
    have hy' : 0 < y :=
      lt_of_le_of_ne hy (fun e => hz (Or.inr e.symm))
    have hp : 0 < (y - x) * Real.log (y / x) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos (sub_pos.mpr hlt)
          (Real.log_pos ((one_lt_div hx').mpr hlt))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt)
          (Real.log_neg (div_pos hy' hx') ((div_lt_one hx').mpr hgt))
    exact (ENNReal.ofReal_pos.mpr hp).ne' h
  · rintro rfl
    simp [diss]

private theorem eq_zero_of_div_four_eq_zero {a : ℝ≥0∞}
    (h : a / 4 = 0) : a = 0 := by
  change a * (4 : ℝ≥0∞)⁻¹ = 0 at h
  exact (mul_eq_zero.mp h).resolve_right (by simp)

theorem detailed_of_zero {Ω : Region} {B : Kernel} {F : Trajectory} {P : ℝ}
    (hm : DissMeasurable Ω B F P) (hd : totalD Ω B F 0 P = 0)
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 P), ∀ᵐ x ∂space Ω,
      ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂angular, 0 ≤ F t (x,v) * F t (x,w) ∧
        0 ≤ F t (x,left v w σ) * F t (x,right v w σ)) :
    LocalBalance Ω B F P := by
  unfold LocalBalance
  have ht := (lintegral_eq_zero_iff' hm.1).mp hd
  filter_upwards [ht, hm.2, hn] with t ht hmt hnt
  have hx := (lintegral_eq_zero_iff' hmt.1).mp ht
  filter_upwards [hx, hmt.2, hnt] with x hx hmx hnx
  unfold Detailed
  have hv := (lintegral_eq_zero_iff' hmx.1).mp
    (eq_zero_of_div_four_eq_zero hx)
  filter_upwards [hv, hmx.2, hnx] with v hv hmv hnv
  have hw := (lintegral_eq_zero_iff' hmv.1).mp hv
  filter_upwards [hw, hmv.2, hnv] with w hw hmw hnw
  have hσ := (lintegral_eq_zero_iff' hmw).mp hw
  filter_upwards [hσ, hnw] with σ hσ hnσ
  intro hB
  have hpos : 0 < ENNReal.ofReal (B v w σ) :=
    ENNReal.ofReal_pos.mpr hB
  exact (diss_zero_iff hnσ.1 hnσ.2).mp
    ((mul_eq_zero.mp hσ).resolve_left hpos.ne')

end Matter
end

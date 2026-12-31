-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Symmetrized
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem pair_factors_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a*b) : 0 < a ∧ 0 < b := by
  constructor
  · exact lt_of_le_of_ne ha (fun h => hab.ne' (by rw [← h, zero_mul]))
  · exact lt_of_le_of_ne hb (fun h => hab.ne' (by rw [← h, mul_zero]))

theorem oriented_log_bound (n : ℕ) {x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (ho : u*v ≤ x*y) :
    let d := (x*y-u*v)*(pairLog n (x,y)-pairLog n (u,v))
    (-(y*u+x*v)) ≤ d ∧
    (diss (x*y) (u*v) ≠ ⊤ → d ≤ (diss (x*y) (u*v)).toReal + (y*u+x*v)) := by
  by_cases he : x*y = u*v
  · have hc : 0 ≤ y*u+x*v := add_nonneg (mul_nonneg hy hu) (mul_nonneg hx hv)
    simp only [he, sub_self, zero_mul]
    exact ⟨neg_nonpos.mpr hc, fun _ => add_nonneg ENNReal.toReal_nonneg hc⟩
  have huv : 0 ≤ u*v := mul_nonneg hu hv
  have hxy : 0 < x*y :=
    lt_of_le_of_lt huv (lt_of_le_of_ne ho (fun h => he h.symm))
  obtain ⟨hx', hy'⟩ := pair_factors_pos hx hy hxy
  have hdiff : 0 ≤ x*y-u*v := sub_nonneg.mpr ho
  let lo := Real.exp (-(n : ℝ))
  let hi := Real.exp (n : ℝ)
  have hl : 0 < lo := Real.exp_pos _
  have hh : lo ≤ hi := by
    change Real.exp (-(n : ℝ)) ≤ Real.exp (n : ℝ)
    rw [Real.exp_le_exp]
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  let C := clip lo hi
  let Y := C x * C y
  let Z := C u * C v
  have hC (t : ℝ) : 0 < C t :=
    lt_of_lt_of_le hl (le_max_left lo (min hi t))
  have hY : 0 < Y := mul_pos (hC x) (hC y)
  have hZ : 0 < Z := mul_pos (hC u) (hC v)
  obtain ⟨hneg, hpos⟩ := clip_majorants hl hh hx' hy' hu hv
  have hcross : (x*y-u*v)*(u/x+v/y) ≤ y*u+x*v := by
    calc
      _ ≤ x*y*(u/x+v/y) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ huv)
          (add_nonneg (div_nonneg hu hx) (div_nonneg hv hy))
      _ = _ := by
        field_simp [hx'.ne', hy'.ne'] <;> ring
  constructor
  · change -(y*u+x*v) ≤ (x*y-u*v)*(Real.log Y - Real.log Z)
    have hlog : Real.log Z - Real.log Y ≤ u/x+v/y := by
      rw [← Real.log_div hZ.ne' hY.ne']
      exact (le_max_right _ _).trans hneg
    calc
      -(y*u+x*v) ≤ -((x*y-u*v)*(Real.log Z - Real.log Y)) :=
        neg_le_neg ((mul_le_mul_of_nonneg_left hlog hdiff).trans hcross)
      _ = _ := by ring
  · intro hd
    change (x*y-u*v)*(Real.log Y - Real.log Z) ≤
      (diss (x*y) (u*v)).toReal + (y*u+x*v)
    have hnz : ¬ (x*y = 0 ∨ u*v = 0) := by
      intro hz
      exact hd (by rw [diss, if_neg he, if_pos hz])
    have huv' : 0 < u*v :=
      lt_of_le_of_ne huv (fun h => hnz (Or.inr h.symm))
    obtain ⟨hu', hv'⟩ := pair_factors_pos hu hv huv'
    have hlr : 0 ≤ Real.log (x*y/(u*v)) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ huv').mpr (by rw [one_mul]; exact ho)
    have hlog : Real.log Y - Real.log Z ≤
        Real.log (x*y/(u*v)) + (u/x+v/y) := by
      have hp : max 0 (Real.log (Y/Z)) ≤
          max 0 (Real.log (x*y/(u*v))) + u/x + v/y :=
        hpos hu' hv'
      rw [max_eq_right hlr, add_assoc] at hp
      rw [← Real.log_div hY.ne' hZ.ne']
      exact (le_max_right _ _).trans hp
    have hD : (diss (x*y) (u*v)).toReal =
        (x*y-u*v)*Real.log (x*y/(u*v)) := by
      have hflip : (u*v-x*y)*Real.log (u*v/(x*y)) =
          (x*y-u*v)*Real.log (x*y/(u*v)) := by
        rw [Real.log_div huv'.ne' hxy.ne', Real.log_div hxy.ne' huv'.ne']
        ring
      rw [diss, if_neg he, if_neg hnz, hflip,
        ENNReal.toReal_ofReal (mul_nonneg hdiff hlr)]
    rw [hD]
    calc
      _ ≤ (x*y-u*v)*(Real.log (x*y/(u*v)) + (u/x+v/y)) :=
        mul_le_mul_of_nonneg_left hlog hdiff
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl hcross

end Matter
end

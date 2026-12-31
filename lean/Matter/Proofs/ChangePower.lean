-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem speed_compare (γ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : y ≤ x)
    (hd : x ≤ 2*y) :
    ENNReal.ofReal (x ^ γ) ≤ ENNReal.ofReal ((2:ℝ)^|γ|) * ENNReal.ofReal (y ^ γ) := by
  have hy' : 0 < y := by linarith
  have htwo : 0 ≤ (2:ℝ) ^ |γ| := by positivity
  rw [← ENNReal.ofReal_mul htwo]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy'.le]
    exact Real.rpow_le_rpow hx.le hd hγ
  · calc
      x ^ γ ≤ y ^ γ := Real.rpow_le_rpow_of_nonpos hy' hy hγ
      _ ≤ (2:ℝ) ^ |γ| * y ^ γ :=
        le_mul_of_one_le_left (Real.rpow_nonneg hy'.le γ)
          (Real.one_le_rpow (by norm_num) (abs_nonneg γ))

theorem half_change {ε : ℝ} (he : ε = 1 ∨ ε = -1) :
    MeasurableSet (goodAngles ε) ∧ MapsTo (angleChange ε) (goodAngles ε) (Icc (-1) 1) ∧
    ∀ x ∈ goodAngles ε, ∀ y ∈ goodAngles ε,
      dist x y ≤ 4 * dist (angleChange ε x) (angleChange ε y) := by
  have heabs : |ε| = 1 := by
    rcases he with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : IsClosed {t : ℝ | |t| ≤ 1} :=
      isClosed_le continuous_id.abs continuous_const
    have h₂ : IsClosed {t : ℝ | 1/2 ≤ ε*t} :=
      isClosed_le continuous_const (continuous_const.mul continuous_id)
    exact (h₁.inter h₂).measurableSet
  · intro t ht
    have ht' : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht.1
    have hs : t^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (sub_nonneg.mpr ht'.1)]
    change -1 ≤ angleChange ε t ∧ angleChange ε t ≤ 1
    rw [← abs_le, angleChange, abs_mul, heabs, one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg t]
  · intro x hx y hy
    have hsum : 1 ≤ |x + y| := by
      have h : 1 ≤ ε * (x + y) := by
        linarith only [hx.2, hy.2]
      simpa only [abs_mul, heabs, one_mul] using
        h.trans (le_abs_self (ε * (x + y)))
    have hdiff : angleChange ε x - angleChange ε y =
        -(ε * (2 * (x - y) * (x + y))) := by
      unfold angleChange
      ring
    rw [Real.dist_eq, Real.dist_eq, hdiff, abs_neg, abs_mul, heabs, one_mul,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg (x - y),
      mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - y))]

end Matter
end

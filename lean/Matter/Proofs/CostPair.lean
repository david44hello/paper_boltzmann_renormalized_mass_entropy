-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LevelCut
public import Matter.Proofs.Measurable
public import Matter.Proofs.SteadyEnergy
public import Matter.Levels

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Preserve both estimates through integration without subtracting
infinite rates. Only the dissipation integrand needs to be measurable. -/
def RatePair (ε : ℝ) (x y d : ℝ≥0∞) : Prop :=
  y ≤ ENNReal.ofReal (2 + 2/ε) * d + ENNReal.ofReal (1+ε) * x ∧
  ENNReal.ofReal (1-ε) * x ≤ ENNReal.ofReal (2 + 2/ε) * d + y

theorem integrate_rate_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x y d : X → ℝ≥0∞} {ε : ℝ}
    (hd : AEMeasurable d μ) (h : ∀ᵐ u ∂μ, RatePair ε (x u) (y u) (d u)) :
    RatePair ε (∫⁻ u, x u ∂μ) (∫⁻ u, y u ∂μ) (∫⁻ u, d u ∂μ) := by
  have hm : AEMeasurable (fun u => ENNReal.ofReal (2+2/ε) * d u) μ := aemeasurable_const.mul hd
  have h₁ := lintegral_mono_ae (h.mono fun _ hu => hu.1)
  have h₂ := lintegral_mono_ae (h.mono fun _ hu => hu.2)
  rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h₁
  rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h₂
  exact ⟨h₁,h₂⟩

theorem rate_pair_point {x y ε B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 < ε) (hb : 0 ≤ B) :
    RatePair ε (ENNReal.ofReal (B*x)) (ENNReal.ofReal (B*y)) (ENNReal.ofReal B * diss x y) := by
  have h := low_rate_cost hx hy he
  have hu : ENNReal.ofReal y ≤ ENNReal.ofReal (2+2/ε) * diss x y + ENNReal.ofReal (1+ε) *
      ENNReal.ofReal x := by
    rw [ENNReal.ofReal_add zero_le_one he.le, ENNReal.ofReal_one, add_mul, one_mul,
      add_comm (ENNReal.ofReal x), ← add_assoc]
    refine (ENNReal.ofReal_le_ofReal (show y ≤ |y-x|+x by linarith [le_abs_self (y-x)])).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) hx]
    exact add_le_add h le_rfl
  have hl : ENNReal.ofReal (1-ε) * ENNReal.ofReal x ≤
      ENNReal.ofReal (2+2/ε) * diss x y + ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_mul' hx]
    by_cases hε : ε ≤ 1
    case neg =>
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_not_ge hε)) hx)]
      exact zero_le
    refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := ε*x)) ?_
    rw [add_assoc, add_comm (ENNReal.ofReal y), ← add_assoc, ENNReal.ofReal_mul he.le]
    refine le_trans ?_ (add_le_add h le_rfl)
    rw [← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hε) hx)
      (mul_nonneg he.le hx), ← ENNReal.ofReal_add (abs_nonneg _) hy]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (y-x)])
  unfold RatePair
  rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hb]
  constructor
  · exact (mul_le_mul_of_nonneg_left hu (zero_le : 0 ≤ ENNReal.ofReal B)).trans_eq
      (by rw [mul_add]; ac_rfl)
  · rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hl (zero_le : 0 ≤ ENNReal.ofReal B)).trans_eq
      (by rw [mul_add]; ac_rfl)

theorem RatePair.sub_le {x y d : ℝ≥0∞} {ε : ℝ} (h : RatePair ε x y d)
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (he : 0 < ε) :
    ENNReal.ofReal |y.toReal-x.toReal| ≤
      ENNReal.ofReal (2+2/ε) * d + ENNReal.ofReal ε * x := by
  by_cases hd : d = ⊤
  · simp [hd, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2+2/ε)).ne']
  have ha := ENNReal.toReal_mono (by finiteness) h.1
  have hb := ENNReal.toReal_mono (by finiteness) h.2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at ha
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) hy,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ 2+2/ε by positivity)] at hb
  have hlo : 1-ε ≤ (ENNReal.ofReal (1-ε)).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hb' := (mul_le_mul_of_nonneg_right hlo
    (ENNReal.toReal_nonneg : 0 ≤ x.toReal)).trans hb
  have hc : |y.toReal - x.toReal| ≤ (2 + 2/ε) * d.toReal + ε*x.toReal := by
    rw [abs_le]
    constructor <;> linarith
  refine (ENNReal.ofReal_le_ofReal hc).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul he.le, ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hd]

end Matter
end

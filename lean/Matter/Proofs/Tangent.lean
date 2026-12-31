-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem gaussian_log {g : Gas} {a c : ℝ} (ha : (Real.exp 1)⁻¹ ≤ a)
    (hg : g =ᵐ[volume] Maxwell a c 0) :
    -1 ≤ Real.log a ∧
    ∀ᵐ v, 0 < g v ∧ Real.log (g v) = Real.log a - c * ‖v‖^2 := by
  have hp : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  have ha' : 0 < a := hp.trans_le ha
  constructor
  · simpa only [Real.log_inv, Real.log_exp] using Real.log_le_log hp ha
  · filter_upwards [hg] with v hv
    rw [hv, Maxwell, sub_zero]
    constructor
    · exact mul_pos ha' (Real.exp_pos _)
    · rw [Real.log_mul ha'.ne' (Real.exp_pos _).ne', Real.log_exp,
        neg_mul, sub_eq_add_neg]

theorem gaussian_finite {g : Gas} {a c : ℝ}
    (hi : Integrable g) (he : kinetic g)
    (hg : ∀ᵐ v, 0 < g v ∧ Real.log (g v) = a - c * ‖v‖^2) : finiteEntropy g := by
  unfold kinetic at he
  unfold finiteEntropy
  have h : Integrable (fun v : V => a * g v - c * (‖v‖ ^ 2 * g v)) :=
    (hi.const_mul a).sub (he.const_mul c)
  refine h.congr ?_
  filter_upwards [hg] with v hv
  change a * g v - c * (‖v‖ ^ 2 * g v) = g v * Real.log (g v)
  rw [hv.2]
  ring

private lemma entropy_tangent {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hb : Real.log y = b) :
    (b + 1) * x - y ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero]
    simpa using hy.le
  · have h : x - y ≤ x * (Real.log x - Real.log y) := by
      calc
        x - y = (x / y - 1) * y := by
          rw [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul]
        _ ≤ (x / y * Real.log (x / y)) * y := by
          apply mul_le_mul_of_nonneg_right _ hy.le
          apply Real.self_sub_one_le_mul_log
          positivity
        _ = x * (Real.log x - Real.log y) := by
          rw [Real.log_div hpos.ne' hy.ne', mul_right_comm,
            div_mul_cancel₀ _ hy.ne']
    calc
      (b + 1) * x - y = (x - y) + x * Real.log y := by
        rw [hb]
        ring
      _ ≤ x * (Real.log x - Real.log y) + x * Real.log y :=
        add_le_add h le_rfl
      _ = x * Real.log x := by ring

theorem tangent_lower {f g : Gas} {a c : ℝ} (hf : ∀ᵐ v, 0 ≤ f v)
    (hi : Integrable f) (he : kinetic f) (hj : Integrable g)
    (hg : ∀ᵐ v, 0 < g v ∧ Real.log (g v) = a - c * ‖v‖^2) :
    DefinedH volume (logDensity f) := by
  unfold kinetic at he
  have hr : Integrable
      (fun v : V => (a + 1) * f v - c * (‖v‖ ^ 2 * f v) - g v) :=
    ((hi.const_mul (a + 1)).sub (he.const_mul c)).sub hj
  unfold DefinedH
  refine hr.abs.mono' ?_ ?_
  · have hm : Continuous (fun x : ℝ => max 0 (-(x * Real.log x))) :=
      continuous_const.max Real.continuous_mul_log.neg
    exact hm.comp_aestronglyMeasurable hi.aestronglyMeasurable
  · filter_upwards [hf, hg] with v hv hgv
    have hl : (a + 1) * f v - c * (‖v‖ ^ 2 * f v) - g v ≤
        f v * Real.log (f v) := by
      calc
        (a + 1) * f v - c * (‖v‖ ^ 2 * f v) - g v =
            (a - c * ‖v‖ ^ 2 + 1) * f v - g v := by ring
        _ ≤ f v * Real.log (f v) := entropy_tangent hv hgv.1 hgv.2
    change ‖max 0 (-(f v * Real.log (f v)))‖ ≤
      |(a + 1) * f v - c * (‖v‖ ^ 2 * f v) - g v|
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((neg_le_neg hl).trans (neg_le_abs _))

end Matter
end

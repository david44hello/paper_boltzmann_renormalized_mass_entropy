-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxStepFormula
public import Matter.Proofs.KernelAbsolute
public import Matter.Proofs.LowerObs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

structure Probe (φ : Gas) (C : ℝ) : Prop where
  cont : Continuous φ
  bounded : ∃ M, ∀ v, |φ v| ≤ M
  nn : 0 ≤ C
  quad : ∀ x : Triple, |diff φ x| ≤ C * speed x ^ 2

theorem from_radial {φ : Gas} (h : RadialTest φ) : ∃ C, Probe φ C := by
  obtain ⟨C,hC,hb⟩ := midpoint_bound h
  obtain ⟨M,hM⟩ := h.2.2
  exact ⟨C,h.2.1.continuous,⟨M,fun v => (hM v).1⟩,hC,
    fun x => absolute_midpoint hC hb x.1.1 x.1.2 x.2⟩

def scale (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_le (n : ℕ) : scale n ≤ 1 := by
  unfold scale; rw [div_le_one (by positivity)]; simp
theorem scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def trunc (n : ℕ) (z : ℝ) : ℝ := if scale n ≤ z then osc z else 0

theorem osc_upper {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) : osc z ≤ 1/z := by
  rw [one_div, ← Real.rpow_neg_one]
  unfold osc
  split
  · exact Real.rpow_le_rpow_of_exponent_ge hz hu (neg_le_neg (Real.sin_le_one _))
  · rw [Real.rpow_neg_one,one_le_inv₀ hz]
    exact hu

theorem trunc_meas (n : ℕ) : Measurable (trunc n) := by
  have hm : Measurable osc := by
    unfold osc
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
      measurable_const
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) hm measurable_const

theorem trunc_bounds (n : ℕ) (z : ℝ) : 0 ≤ trunc n z ∧ trunc n z ≤ (n:ℝ)+1 := by
  unfold trunc
  split
  · rename_i h
    have hp := (scale_pos n).trans_le h
    refine ⟨(oscillating_hyp.positive _ hp).le,?_⟩
    rcases le_total z 1 with hs|hs
    · refine (osc_upper hp hs).trans ((one_div_le_one_div_of_le (scale_pos n) h).trans ?_)
      simp [scale]
    · rw [osc_shape.2.2.1 z hs]; simp
  · exact ⟨le_rfl,by positivity⟩

def k (φ : Gas) (x : Triple) : ℝ := osc (speed x) * diff φ x
def kN (n : ℕ) (φ : Gas) (x : Triple) : ℝ := trunc n (speed x) * diff φ x

@[fun_prop] theorem speed_cont : Continuous speed := by unfold speed v₁ v₂; fun_prop

theorem diff_cont {φ : Gas} (hc : Continuous φ) : Continuous (diff φ) := by
  have h3 : Continuous v₃ := by unfold v₃ left; fun_prop
  have h4 : Continuous v₄ := by unfold v₄ right; fun_prop
  exact (((hc.comp h3).add (hc.comp h4)).sub
    (hc.comp continuous_fst.fst)).sub (hc.comp continuous_fst.snd)

variable {φ : Gas} {C : ℝ}

theorem k_small (h : Probe φ C) (x : Triple) (hx : speed x ≤ 1) :
    |k φ x| ≤ C * speed x := by
  have hn : 0 ≤ speed x := norm_nonneg _
  rcases hn.eq_or_lt with hz|hz
  · have hd := h.quad x
    simp only [← hz,zero_pow (by decide : 2 ≠ 0),mul_zero,abs_nonpos_iff] at hd
    simp [k,hd,hz.symm]
  rw [k,abs_mul,abs_of_pos (oscillating_hyp.positive _ hz)]
  exact (mul_le_mul (osc_upper hz hx) (h.quad _) (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp)

theorem k_cont (h : Probe φ C) : Continuous (k φ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hz : speed x = 0
  · have hk := k_small h x (by rw [hz]; norm_num)
    rw [hz,mul_zero,abs_nonpos_iff] at hk
    rw [ContinuousAt,hk]
    have ht : Tendsto (fun y => C*speed y) (𝓝 x) (𝓝 0) := by
      simpa only [hz,mul_zero] using (speed_cont.tendsto x).const_mul C
    apply squeeze_zero_norm' _ ht
    filter_upwards [(speed_cont.tendsto x).eventually
      (gt_mem_nhds (by rw [hz]; norm_num : speed x < 1))] with y hy
    exact k_small h y hy.le
  have hp := lt_of_le_of_ne (show 0 ≤ speed x from norm_nonneg _) (Ne.symm hz)
  exact (oscillating_hyp.continuous.continuousAt (Ioi_mem_nhds hp) |>.comp
    speed_cont.continuousAt).mul (diff_cont h.cont).continuousAt

theorem k_error (h : Probe φ C) (n : ℕ) (x : Triple) :
    |kN n φ x - k φ x| ≤ C*scale n := by
  unfold kN trunc
  split
  · simp only [k,sub_self,abs_zero]; exact mul_nonneg h.nn (scale_pos _).le
  · rename_i hx
    rw [zero_mul,zero_sub,abs_neg]
    have hl := (not_le.mp hx).le
    exact (k_small h x (hl.trans (scale_le n))).trans (mul_le_mul_of_nonneg_left hl h.nn)

end Approx

end Matter
end

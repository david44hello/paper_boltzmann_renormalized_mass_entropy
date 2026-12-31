-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Crossing
public import Matter.Proofs.LiftShift
public import Matter.Proofs.RateMeas

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def capSlope (c x : ℝ) := max 0 (min 1 (c+1-x))
def softCap (c x : ℝ) := ∫ y in (0:ℝ)..x, capSlope c y

theorem slope_cont (c : ℝ) : Continuous (capSlope c) := by
  unfold capSlope
  fun_prop

theorem soft_deriv (c x : ℝ) : HasDerivAt (softCap c) (capSlope c x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((slope_cont c).intervalIntegrable 0 x)
    ((slope_cont c).stronglyMeasurableAtFilter volume (𝓝 x)) (slope_cont c).continuousAt

theorem soft_allowed {c : ℝ} (hc : 0 < c) : Allowed (softCap c) := by
  constructor
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (soft_deriv c x).differentiableAt, ?_⟩
    rw [show deriv (softCap c) = capSlope c from funext fun x => (soft_deriv c x).deriv]
    exact slope_cont _
  refine ⟨c+2, fun x hx => ?_⟩
  rw [(soft_deriv c x).deriv, capSlope, abs_of_nonneg (le_max_left _ _)]
  by_cases h : x ≤ c+1
  · have h1 : max 0 (min 1 (c+1-x)) ≤ (1:ℝ) := max_le zero_le_one (min_le_left _ _)
    nlinarith
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  positivity

theorem soft_identity {c x : ℝ} (hc : 0 < c) (hx : x ≤ c) : softCap c x = x := by
  have h : (∫ y in (0:ℝ)..x, capSlope c y) = ∫ _ in (0:ℝ)..x, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have h' : u ≤ c := hu.2.trans (max_le hc.le hx)
    rw [capSlope, min_eq_left (by linarith), max_eq_right zero_le_one]
  simpa [softCap] using h

theorem soft_mono (c : ℝ) : Monotone (softCap c) :=
  monotone_of_deriv_nonneg (fun x => (soft_deriv c x).differentiableAt)
    (fun x => by rw [(soft_deriv c x).deriv]; exact le_max_left _ _)

theorem soft_bound {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    |softCap c x| ≤ c+1 := by
  have hn : 0 ≤ softCap c x :=
    (soft_identity hc hc.le).symm.le.trans (soft_mono c hx)
  rw [abs_of_nonneg hn, softCap, intervalIntegral.integral_of_le hx]
  apply le_trans (b := ∫ y in Ioc (0:ℝ) x, (Ioc (0:ℝ) (c+1)).indicator (fun _ => (1:ℝ)) y)
  · apply setIntegral_mono_on ((slope_cont c).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((integrableOn_const (by simp)).indicator measurableSet_Ioc) measurableSet_Ioc
    intro y hy
    rw [capSlope, indicator_apply]
    split_ifs with h
    · exact max_le zero_le_one (min_le_left _ _)
    · exact max_le le_rfl ((min_le_right _ _).trans (sub_nonpos.mpr
        (le_of_not_ge (fun hh => h ⟨hy.1, hh⟩))))
  rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioc_of_le (by simp [hx]; linarith)]
  simp

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RampDerivative

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem ramp_smooth (a δ : ℝ) : ContDiff ℝ smoothOrder (ramp a δ) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const δ)

theorem time_cut_test {s t T δ : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hd : 0 < δ)
    (hδ : δ < (t-s)/4) :
    testTime T (timeCut s t δ) ∧ ∀ u, deriv (timeCut s t δ) u =
      deriv (ramp (s+δ) δ) u - deriv (ramp (t-2*δ) δ) u := by
  have h : tsupport (timeCut s t δ) ⊆ Icc (s+δ) (t-δ) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    change timeCut s t δ u ≠ 0 at hu
    constructor
    · by_contra! h
      exact hu (by rw [timeCut, ramp_eq_zero hd h.le, ramp_eq_zero hd (by linarith), sub_zero])
    · by_contra! h
      exact hu (by rw [timeCut, ramp_eq_one hd (by linarith), ramp_eq_one hd (by linarith), sub_self])
  have hsm : ContDiff ℝ smoothOrder (timeCut s t δ) :=
    (ramp_smooth (s+δ) δ).sub (ramp_smooth (t-2*δ) δ)
  refine ⟨⟨hsm, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨ha,hb⟩ := h hu
    exact ⟨by linarith, by linarith⟩
  · intro u
    exact ((ramp_smooth _ _).differentiable (by simp [smoothOrder]) u).hasDerivAt.sub
      ((ramp_smooth _ _).differentiable (by simp [smoothOrder]) u).hasDerivAt |>.deriv
end Matter
end

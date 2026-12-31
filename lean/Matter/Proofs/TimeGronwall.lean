-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem general_gronwall {T A C : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ A) (hc : 0 < C) :
    ∃ K : ℝ, ∀ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) → (∀ u ∈ Icc 0 T, 0 ≤ y u) →
      (∀ u ∈ Icc 0 T, y u ≤ A + C * ∫ s in Icc 0 u, y s) →
      ∀ u ∈ Icc 0 T, y u ≤ K := by
  refine ⟨2 * A * Real.exp ((2 * C) * T), ?_⟩
  intro y hy h0 hineq u hu
  -- The maximum M of exp (-2Cu) * y u is attained at some x.
  obtain ⟨M, hM0, x, hx, hxM, hle⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∃ x ∈ Icc (0 : ℝ) T,
      y x = M * Real.exp ((2 * C) * x) ∧ ∀ s ∈ Icc (0 : ℝ) T, y s ≤ M * Real.exp ((2 * C) * s) := by
    have hc : Continuous (fun v : ℝ => Real.exp (-((2 * C) * v))) := by fun_prop
    have hcont : ContinuousOn (fun v : ℝ => Real.exp (-((2 * C) * v)) * y v) (Icc 0 T) :=
      hc.continuousOn.mul hy
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hcont
    have key : ∀ s : ℝ, y s = (Real.exp (-((2 * C) * s)) * y s) * Real.exp ((2 * C) * s) := by
      intro s
      have h1 : Real.exp (-((2 * C) * s)) * Real.exp ((2 * C) * s) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc y s = (Real.exp (-((2 * C) * s)) * Real.exp ((2 * C) * s)) * y s := by rw [h1, one_mul]
        _ = (Real.exp (-((2 * C) * s)) * y s) * Real.exp ((2 * C) * s) := by ring
    refine ⟨Real.exp (-((2 * C) * x)) * y x, mul_nonneg (Real.exp_pos _).le (h0 x hx),
      x, hx, key x, ?_⟩
    intro s hs
    have h : Real.exp (-((2 * C) * s)) * y s ≤ Real.exp (-((2 * C) * x)) * y x :=
      isMaxOn_iff.mp hmax s hs
    calc y s = (Real.exp (-((2 * C) * s)) * y s) * Real.exp ((2 * C) * s) := key s
      _ ≤ (Real.exp (-((2 * C) * x)) * y x) * Real.exp ((2 * C) * s) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  -- The integral of the exponential bound, by the fundamental theorem of calculus.
  have hd : ∀ s : ℝ, HasDerivAt (fun v : ℝ => M * Real.exp ((2 * C) * v) / 2)
      (C * (M * Real.exp ((2 * C) * s))) s := by
    intro s
    have h1 : HasDerivAt (fun v : ℝ => (2 * C) * v) (2 * C) s :=
      ((hasDerivAt_id' s).const_mul (2 * C)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun v : ℝ => Real.exp ((2 * C) * v)) (Real.exp ((2 * C) * s) * (2 * C)) s := h1.exp
    exact ((h2.const_mul M).div_const 2).congr_deriv (by ring)
  have hgc : Continuous (fun s : ℝ => M * Real.exp ((2 * C) * s)) := by fun_prop
  have hF : ∫ s in (0 : ℝ)..x, C * (M * Real.exp ((2 * C) * s))
      = M * Real.exp ((2 * C) * x) / 2 - M * Real.exp ((2 * C) * 0) / 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => M * Real.exp ((2 * C) * v) / 2)
      (fun s _ => hd s) ((continuous_const.mul hgc).intervalIntegrable 0 x)
  rw [mul_zero, Real.exp_zero, mul_one] at hF
  have hG : C * ∫ s in Icc 0 x, M * Real.exp ((2 * C) * s) = M * Real.exp ((2 * C) * x) / 2 - M / 2 := by
    rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]
    exact hF
  have hyi : IntegrableOn y (Icc 0 x) volume :=
    (hy.mono (Icc_subset_Icc le_rfl hx.2)).integrableOn_Icc
  have hgi : IntegrableOn (fun s : ℝ => M * Real.exp ((2 * C) * s)) (Icc 0 x) volume :=
    hgc.continuousOn.integrableOn_Icc
  have hI : ∫ s in Icc 0 x, y s ≤ ∫ s in Icc 0 x, M * Real.exp ((2 * C) * s) :=
    setIntegral_mono_on hyi hgi measurableSet_Icc
      (fun s hs => hle s ⟨hs.1, hs.2.trans hx.2⟩)
  -- Evaluate the hypothesis at the maximizer.
  have hMA : M ≤ 2 * A := by
    have h1 := hineq x hx
    have h2 : 0 ≤ M * Real.exp ((2 * C) * x) := mul_nonneg hM0 (Real.exp_pos _).le
    have hCI := mul_le_mul_of_nonneg_left hI hc.le
    rw [hG] at hCI
    rw [hxM] at h1
    linarith
  have hexp : Real.exp ((2 * C) * u) ≤ Real.exp ((2 * C) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  calc y u ≤ M * Real.exp ((2 * C) * u) := hle u hu
    _ ≤ 2 * A * Real.exp ((2 * C) * T) :=
      mul_le_mul hMA hexp (Real.exp_pos _).le (by linarith)

theorem moment_gronwall {T A : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ A) :
    ∃ C : ℝ, ∀ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) → (∀ u ∈ Icc 0 T, 0 ≤ y u) →
      (∀ u ∈ Icc 0 T, y u ≤ A + ∫ s in Icc 0 u, y s) →
      ∀ u ∈ Icc 0 T, y u ≤ C := by
  obtain ⟨K, hK⟩ := general_gronwall ht ha (show (0:ℝ) < 1 by norm_num)
  simp only [one_mul] at hK
  exact ⟨K, hK⟩
end Matter
end

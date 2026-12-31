-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Pass from the difference of two finite regularizations to an extended
entropy identity, even when both limiting entropies are infinite. -/
theorem entropy_add_limit (x y : ℕ → ℝ) {H₀ H₁ : EReal} {D : ℝ≥0∞}
    (hy : H₁ ≠ ⊥)
    (h₀ : Tendsto (fun n => (x n : EReal)) atTop (𝓝 H₀))
    (h₁ : Tendsto (fun n => (y n : EReal)) atTop (𝓝 H₁))
    (hd : Tendsto (fun n => ((x n - y n : ℝ) : EReal)) atTop (𝓝 (D : EReal))) :
    H₁ + (D : EReal) = H₀ := by
  have hc : ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
      (H₁, (D : EReal)) := by
    apply EReal.continuousAt_add <;> simp [hy]
  have hsum : Tendsto (fun n => (y n : EReal) + ((x n - y n : ℝ) : EReal))
      atTop (𝓝 (H₁ + (D : EReal))) :=
    hc.tendsto.comp (h₁.prodMk_nhds hd)
  have hxy : ∀ n, y n + (x n - y n) = x n := fun n => by ring
  refine tendsto_nhds_unique ?_ h₀
  simpa only [← EReal.coe_add, hxy] using hsum

theorem entropy_finite_of_le {a b : EReal} {D : ℝ≥0∞} (ha : a ≠ ⊥) (hb : b ≠ ⊤)
    (h : a + (D : EReal) ≤ b) : a ≠ ⊤ ∧ D ≠ ⊤ := by
  constructor
  · intro hat
    have hD : (D : EReal) ≠ ⊥ := by simp
    rw [hat, EReal.top_add_of_ne_bot hD] at h
    exact hb (top_unique h)
  · intro hDt
    have ht : ((⊤ : ℝ≥0∞) : EReal) = ⊤ := by simp
    rw [hDt, ht, EReal.add_top_of_ne_bot ha] at h
    exact hb (top_unique h)
end Matter
end

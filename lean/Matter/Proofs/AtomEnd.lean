-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.AtomODE
public import Matter.Proofs.AtomGrowth
public import Matter.Proofs.AtomInterval
public import Matter.Proofs.WeakMass

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem growth_tests_false {α : ℝ} (ha : 0 < α) (tests : GrowthTests α) : False := by
  obtain ⟨s, t, c, K, Y, hst, hc, hK, hY, ht⟩ := tests
  refine growth_impossible (c := c*(t-s)) (K := K) (B := (∫⁻ x in Icc s t, Y x).toReal)
    (mul_pos hc (sub_pos.mpr hst)) ha ?_ hK
  intro δ hδ
  obtain ⟨r, u, hr, hd, hu, hp, hb, hderiv⟩ := ht δ hδ
  refine ⟨r, hr, hd, ?_⟩
  have hlog := log_growth hst.le hp hu hY hderiv
  have hpos : 0 < u t := zero_lt_one.trans_le (hp t ⟨hst.le, le_rfl⟩)
  refine le_trans ?_ (Real.log_le_log hpos hb)
  convert hlog using 1
  ring

/-- If a persistent positive atom forces the growing tests, it cannot arise
from an absolutely continuous initial state and a continuous injection. -/
theorem atom_end {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (weak : WeakSource A g J μ) (hinj : Injection J) {α : ℝ} (ha : 0 < α)
    (hinc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → atom μ t ≤ atom μ s + J t - J s)
    (hcost : PersistentCost A μ) (hfast : ∀ t ≥ 0, FastBand μ t)
    (hslow : ∀ s t : ℝ, 0 ≤ s → s < t → ContinuousAt (atom μ) s →
      ∀ δ : ℝ, 0 < δ → ∃ r b : ℝ, 0 < r ∧ s < b ∧ b ≤ t ∧
        ∀ x ∈ Icc s b, annulusMass (μ x) r ≤ ENNReal.ofReal δ)
    (step : GrowthStep A α μ) : ∀ t ≥ 0, atom μ t = 0 := by
  intro t ht
  have hn : 0 ≤ atom μ t := ENNReal.toReal_nonneg
  by_contra hne
  obtain ⟨a, κ, h0, hat, hκ, hpos⟩ :=
    positive_atom_interval _ _ hinj.1 (initial_atom weak) hinc t ht (lt_of_le_of_ne hn (Ne.symm hne))
  obtain ⟨s, hs, hc⟩ := atom_continuity_point _ _ hinj.1 hinc a t h0 hat
  have hs0 := h0.trans hs.1.le
  have hb : ∀ x ∈ Icc s t, κ ≤ atom μ x := by
    intro x hx
    have h := hpos x ⟨hs.1.le.trans hx.1, hx.2⟩
    linarith
  exact growth_tests_false ha (step s t κ hs0 hs.2 hκ hb (hfast t ht)
    (hcost s t κ hs0 hs.2 hκ hb) (hslow s t hs0 hs.2 hc))

end Matter
end

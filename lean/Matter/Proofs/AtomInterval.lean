-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem positive_atom_interval (M J : ℝ → ℝ) (hj : ContinuousOn J (Ici 0))
    (h0 : M 0 = 0) (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → M t ≤ M s + J t - J s)
    (b : ℝ) (hb : 0 ≤ b) (hM : 0 < M b) :
    ∃ a κ : ℝ, 0 ≤ a ∧ a < b ∧ 0 < κ ∧ ∀ t ∈ Icc a b, 2*κ ≤ M t := by
  have hb' : 0 < b := by
    apply lt_of_le_of_ne hb
    intro he
    rw [← he, h0] at hM
    exact lt_irrefl _ hM
  have hjb : ContinuousAt J b := hj.continuousAt (Ici_mem_nhds hb')
  obtain ⟨δ, hδ, hJ⟩ :=
    Metric.continuousAt_iff.mp hjb (M b / 3) (by linarith)
  refine ⟨max 0 (b - δ / 2), M b / 3, le_max_left _ _,
    max_lt_iff.mpr ⟨hb', by linarith⟩, by linarith, ?_⟩
  rintro t ⟨hat, htb⟩
  obtain ⟨ht, ht'⟩ := max_le_iff.mp hat
  have hnear : dist (J t) (J b) < M b / 3 := by
    apply hJ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rw [Real.dist_eq, abs_lt] at hnear
  linarith [hnear.1, h t b ht htb]

theorem atom_continuity_point (M J : ℝ → ℝ) (hj : ContinuousOn J (Ici 0))
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → M t ≤ M s + J t - J s)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ t ∈ Ioo a b, ContinuousAt M t := by
  let F : ℝ → ℝ := fun x => J (max 0 x) - M (max 0 x)
  have hF : Monotone F := by
    intro s t hst
    dsimp only [F]
    linarith [h (max 0 s) (max 0 t) (le_max_left _ _)
      (max_le_max (le_refl (0 : ℝ)) hst)]
  by_contra hn
  have hc : (Ioo a b).Countable := by
    apply hF.countable_not_continuousAt.mono
    intro t ht
    change ¬ ContinuousAt F t
    intro hFt
    apply hn
    refine ⟨t, ht, ?_⟩
    have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
    have hjt : ContinuousAt J t := hj.continuousAt (Ici_mem_nhds ht0)
    apply (hjt.sub hFt).congr
    filter_upwards [Ici_mem_nhds ht0] with x hx
    simp [F, max_eq_right (show 0 ≤ x from hx)]
  have hz : volume (Ioo a b) = 0 := by
    apply hc.measure_zero
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

end Matter
end

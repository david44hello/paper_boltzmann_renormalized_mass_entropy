-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem separated_set {Z : Set V} {z : ℝ} (hz : 0 < z)
    (hZ : volume Z = ENNReal.ofReal z) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V,
      ENNReal.ofReal (z/2) ≤ volume {w | w ∈ Z ∧ c ≤ ‖v-w‖} := by
  obtain ⟨U,hu,ho,hU⟩ := Set.exists_isOpen_lt_of_lt ({0} : Set V)
    (ENNReal.ofReal (z/2)) (μ := volume) (by simp [hz])
  obtain ⟨c,hc,hsub⟩ := Metric.isOpen_iff.mp ho 0 (hu (mem_singleton _))
  refine ⟨c,hc,?_⟩
  intro v
  let S := {w | w ∈ Z ∧ c ≤ ‖v-w‖}
  let B := (fun w => w + (-v)) ⁻¹' U
  have hB : volume B = volume U :=
    (measurePreserving_add_right volume (-v)).measure_preimage ho.measurableSet.nullMeasurableSet
  have hi : Z ⊆ B ∪ S := by
    intro w hw
    by_cases h : c ≤ ‖v-w‖
    · exact Or.inr ⟨hw,h⟩
    · apply Or.inl
      apply hsub
      rw [Metric.mem_ball,dist_zero_right]
      change ‖w + -v‖ < c
      rw [← sub_eq_add_neg,norm_sub_rev]
      exact lt_of_not_ge h
  have hle := (measure_mono (μ := volume) hi).trans (measure_union_le _ _)
  rw [hZ,hB] at hle
  apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (z/2)) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  exact hle.trans (add_le_add hU.le le_rfl)
end Matter
end

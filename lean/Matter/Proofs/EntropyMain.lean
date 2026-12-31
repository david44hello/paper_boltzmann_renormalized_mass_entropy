-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.EntropyInputs
public import Matter.Proofs.EntropyLift

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Finite initial entropy and the identity imply finite entropy at all
times and finite production. -/
theorem finite_of_identity {Ω : Region} {B : Kernel} {F : Trajectory} {T : ℝ}
    (ht : 0 ≤ T) (en : EBound Ω F (Icc 0 T))
    (pos : ∀ t ∈ Icc 0 T, PositionMoment Ω (F t))
    (sol : Solution Ω B (Icc 0 T) F)
    (hid : HIdentity Ω B F T) (ha : Admissible Ω (F 0)) :
    (∀ t ∈ Icc 0 T, Admissible Ω (F t)) ∧ totalD Ω B F 0 T ≠ ⊤ := by
  have htop : H Ω (F 0) ≠ ⊤ := by
    unfold H extendedH
    rw [ite_eq_left ha.2.2.1]
    simp
  have finite (t : ℝ) (h : t ∈ Icc 0 T) := entropy_finite_of_le
    (H_ne_bot Ω (F t)) htop (hid 0 t le_rfl h.1 h.2).le
  refine ⟨?_, (finite T ⟨ht, le_rfl⟩).2⟩
  intro t h
  obtain ⟨E, hE⟩ := en
  refine ⟨sol.integrable t h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t h), ?_, pos t h⟩
  have aux := (finite t h).1
  by_contra hi
  exact aux (by unfold H extendedH; rw [ite_eq_right hi])

/-- Theorem 1.8, conditional on the cutoff balances, propagation of position
moment and mass, and the regularized collision limit. -/
theorem theorem_1_8 (mom : MomentStep) (test : TestingStep) (lim : LimitStep) :
    EntropyTheorem := by
  intro Ω γ b F T hΩ hb ht sol en hn h0
  obtain ⟨hm, hx⟩ := mom Ω γ b F T hΩ hb ht sol en hn h0
  have hid := cut_identity sol en hx (test Ω γ b F T hΩ hb ht sol en hn)
    (lim Ω γ b F T hΩ hb ht sol en hn)
  refine ⟨hm, ?_, hid, finite_of_identity ht en hx sol hid⟩
  obtain ⟨E, hE⟩ := en
  intro t h
  exact negative_part_finite (sol.integrable t h) (sol.nonneg t h)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t h)) (hx t h)

end Matter
end

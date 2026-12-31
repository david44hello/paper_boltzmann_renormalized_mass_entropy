-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem continuous_coord (i : Fin 3) : Continuous (fun x : V => x i) := by
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  exact LinearMap.continuous_of_finiteDimensional L

private theorem mem_cellBox_iff (k : Brick) (x : V) :
    x ∈ cellBox k ↔
      ∀ i : Fin 3, x i ∈ if k i then Ico (-1 : ℝ) 0 else Ico (0 : ℝ) 1 := by
  simp only [cellBox, cube, mem_setOf_eq]
  refine forall_congr' fun i => ?_
  have hsub : (x - move k) i = x i - if k i then (-1 : ℝ) else 0 := by
    simp [move]
  rw [hsub]
  cases k i
  · simp
  · rw [if_pos (rfl : true = true), if_pos (rfl : true = true)]
    simp only [mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem brick_sets :
    (∀ k, MeasurableSet (cellBox k)) ∧
    Pairwise (fun k j => Disjoint (cellBox k) (cellBox j)) ∧
    (⋃ k, cellBox k) = bigBox := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have heq : cellBox k =
        ⋂ i : Fin 3, (fun x : V => x i) ⁻¹' (if k i then Ico (-1 : ℝ) 0 else Ico (0 : ℝ) 1) := by
      ext x
      simp [mem_cellBox_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i => (continuous_coord i).measurable ?_
    cases k i <;> simp [measurableSet_Ico]
  · intro k j hkj
    rw [Set.disjoint_left]
    intro x hxk hxj
    have ⟨i, hi⟩ : ∃ i, k i ≠ j i := by
      by_contra h
      push_neg at h
      exact hkj (funext h)
    have h1 := (mem_cellBox_iff k x).mp hxk i
    have h2 := (mem_cellBox_iff j x).mp hxj i
    cases hk : k i <;> cases hj : j i
    · exact hi (hk.trans hj.symm)
    · simp [hk, hj] at h1 h2
      linarith [h1.1, h2.2]
    · simp [hk, hj] at h1 h2
      linarith [h1.2, h2.1]
    · exact hi (hk.trans hj.symm)
  · ext x
    simp only [mem_iUnion, bigBox, mem_setOf_eq]
    constructor
    · rintro ⟨k, hxk⟩ i
      have hi := (mem_cellBox_iff k x).mp hxk i
      cases hk : k i
      · simp [hk] at hi
        exact ⟨by linarith [hi.1], hi.2⟩
      · simp [hk] at hi
        exact ⟨hi.1, by linarith [hi.2]⟩
    · intro hx
      classical
      refine ⟨fun i => decide (x i < 0), (mem_cellBox_iff _ x).mpr fun i => ?_⟩
      obtain ⟨hlo, hhi⟩ := hx i
      by_cases h : x i < 0
      · simp [h, hlo]
      · simp [h, hhi, not_lt.mp h]

theorem brick_move (k : Brick) (i : Fin 3) : ∃ z : ℤ, move k i = z := by
  have h : move k i = if k i then (-1 : ℝ) else 0 := by
    simp [move]
  rw [h]
  cases k i
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp⟩
end Matter
end

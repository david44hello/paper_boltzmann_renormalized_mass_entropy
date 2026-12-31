-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem integrate_tiles {T : ℝ} {G : SpaceTime → ℝ}
    (hpart : (∀ k, MeasurableSet (cellBox k)) ∧
      Pairwise (fun k j => Disjoint (cellBox k) (cellBox j)) ∧
      (⋃ k, cellBox k) = bigBox)
    (hshift : ∀ k, MeasurePreserving (shift (move k)) (timePhase (.box 3) 0 T)
      ((volume : Measure SpaceTime).restrict (cylinder T (cellBox k))))
    (hemb : ∀ k, MeasurableEmbedding (shift (move k)))
    (hz : ∀ z, z.2.1 ∉ bigBox → G z = 0)
    (hi : ∀ k, Integrable (fun z => G (shift (move k) z)) (timePhase (.box 3) 0 T)) :
    (∫ z in Icc 0 T ×ˢ univ, G z) =
      ∫ z, ∑ k : Brick, G (shift (move k) z) ∂timePhase (.box 3) 0 T := by
  classical
  let A := fun k => cylinder T (cellBox k)
  have hm : ∀ k, MeasurableSet (A k) :=
    fun k => measurableSet_Icc.prod ((hpart.1 k).prod MeasurableSet.univ)
  have hdis : Pairwise (fun k j => Disjoint (A k) (A j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (hpart.2.1 h) hi.2.1 hj.2.1
  have hint (k : Brick) : IntegrableOn G (A k) := by
    exact ((hshift k).integrable_comp_emb (hemb k)).mp (hi k)
  have ht : MeasurableSet (Icc 0 T ×ˢ (univ : Set Phase)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have heq : (Icc 0 T ×ˢ (univ : Set Phase)).indicator G = (⋃ k, A k).indicator G := by
    ext z
    by_cases h : z.2.1 ∈ bigBox
    · have hmem : z ∈ ⋃ k, A k ↔ z.1 ∈ Icc 0 T := by
        rw [← hpart.2.2] at h
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        exact ⟨fun hz => by obtain ⟨j,hj⟩ := mem_iUnion.mp hz; exact hj.1,
          fun hu => mem_iUnion.mpr ⟨k,hu,hk,mem_univ _⟩⟩
      by_cases ht : z.1 ∈ Icc 0 T
      · rw [Set.indicator_of_mem (mem_prod.mpr ⟨ht,mem_univ _⟩),
          Set.indicator_of_mem (hmem.mpr ht)]
      · rw [Set.indicator_of_notMem (fun h : z ∈ Icc 0 T ×ˢ (univ : Set Phase) => ht h.1),Set.indicator_of_notMem (mt hmem.mp ht)]
    · rw [Set.indicator_apply,Set.indicator_apply,hz z h]
      simp
  rw [← integral_indicator ht, heq, integral_indicator (MeasurableSet.iUnion hm),
    integral_iUnion_fintype hm hdis hint, integral_finsetSum _ (fun k _ => hi k)]
  exact Finset.sum_congr rfl fun k _ => ((hshift k).integral_comp (hemb k) G).symm
end Matter
end

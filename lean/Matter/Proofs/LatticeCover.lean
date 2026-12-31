-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem add_grid_mem_cube (x : V) :
    x + grid (fun j => -⌊x j⌋) ∈ cube := by
  show ∀ i : Fin 3, (x + grid (fun j => -⌊x j⌋)) i ∈ Ico (0:ℝ) 1
  intro i
  have h1 : (x + grid (fun j => -⌊x j⌋)) i = x i + ((-⌊x i⌋ : ℤ) : ℝ) := by
    first
      | rfl
      | simp [grid]
  have h2 : ((⌊x i⌋ : ℤ) : ℝ) ≤ x i := Int.floor_le (x i)
  have h3 : x i < ((⌊x i⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (x i)
  rw [h1, Int.cast_neg]
  exact ⟨by linarith, by linarith⟩

private theorem measurable_coord (i : Fin 3) : Measurable (fun x : V => x i) := by
  first
    | fun_prop
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).continuous.measurable
    | measurability

private theorem measurableSet_cube : MeasurableSet cube := by
  have h : cube = ⋂ i : Fin 3, (fun x : V => x i) ⁻¹' Ico (0:ℝ) 1 := by
    ext x
    simp only [cube, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  rw [h]
  exact MeasurableSet.iInter fun i => measurable_coord i measurableSet_Ico

private theorem phase_box_eq :
    phase (.box 3) = (volume : Measure Phase).restrict (cube ×ˢ (univ : Set V)) := by
  have h : ((volume : Measure V).restrict cube).prod ((volume : Measure V).restrict univ) =
      ((volume : Measure V).prod (volume : Measure V)).restrict (cube ×ˢ (univ : Set V)) := by
    first
      | exact Measure.prod_restrict _ _
      | exact Measure.prod_restrict
  rw [Measure.restrict_univ] at h
  exact h

private theorem drift_measurePreserving (a : V) :
    MeasurePreserving (drift a) (volume : Measure Phase) (volume : Measure Phase) := by
  have h := (measurePreserving_add_right (volume : Measure V) a).prod
    (MeasurePreserving.id (volume : Measure V))
  exact h

theorem grid_cover :
    (⋃ k : Lattice, (drift (grid k)) ⁻¹' (cube ×ˢ (univ : Set V))) = univ := by
  rw [Set.eq_univ_iff_forall]
  intro p
  rw [Set.mem_iUnion]
  refine ⟨fun j => -⌊p.1 j⌋, ?_⟩
  show p.1 + grid (fun j => -⌊p.1 j⌋) ∈ cube ∧ p.2 ∈ (univ : Set V)
  exact ⟨add_grid_mem_cube p.1, Set.mem_univ _⟩

theorem eq_lift_of_cube {g : State} (hp : latticePeriodic g)
    (hz : ∀ᵐ p ∂phase (.box 3), g p = 0) : ∀ᵐ p, g p = 0 := by
  have hs : MeasurableSet (cube ×ˢ (univ : Set V)) :=
    measurableSet_cube.prod MeasurableSet.univ
  rw [phase_box_eq] at hz
  have hz' : ∀ᵐ p : Phase, p ∈ cube ×ˢ (univ : Set V) → g p = 0 :=
    (ae_restrict_iff' hs).1 hz
  have h1 : ∀ᵐ p : Phase, ∀ k : Lattice,
      drift (grid k) p ∈ cube ×ˢ (univ : Set V) → g (drift (grid k) p) = 0 := by
    rw [ae_all_iff]
    intro k
    have h := (drift_measurePreserving (grid k)).quasiMeasurePreserving.ae hz'
    exact h
  have h2 : ∀ᵐ p : Phase, ∀ k : Lattice, g (drift (grid k) p) = g p := by
    rw [ae_all_iff]
    exact hp
  filter_upwards [h1, h2] with p hp1 hp2
  have hm : p ∈ ⋃ k : Lattice, (drift (grid k)) ⁻¹' (cube ×ˢ (univ : Set V)) := by
    rw [grid_cover]
    exact Set.mem_univ p
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hm
  exact (hp2 k).symm.trans (hp1 k hk)

end Matter
end

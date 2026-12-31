-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Axis

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem axis_cube : MeasurePreserving (fun x : V => x 0) (space circle)
    (volume.restrict (Ico (0:ℝ) 1)) := by
  have hm : Measurable (fun x : V => x 0) := by fun_prop
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  let I := Ico (0:ℝ) 1
  have hi : MeasurableSet I := measurableSet_Ico
  have he : (fun x : V => x 0) ⁻¹' s ∩ cube = splitAxes ⁻¹' ((s ∩ I) ×ˢ I ×ˢ I) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, splitAxes_apply, mem_prod, cube, mem_setOf_eq]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨⟨h,hx 0⟩,hx 1,hx 2⟩
    · rintro ⟨⟨h,h₀⟩,h₁,h₂⟩
      refine ⟨h,fun i => ?_⟩
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  change Measure.map (fun x : V => x 0) (volume.restrict cube) s = _
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), he,
    splitAxes_preserve.measure_preimage (((hs.inter hi).prod (hi.prod hi)).nullMeasurableSet),
    Measure.restrict_apply hs, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp [I, Real.volume_Ico]

theorem ae_coord_ne : ∀ᵐ v : V, v 0 ≠ 0 := by
  have he : {v : V | ¬ v 0 ≠ 0} = splitAxes ⁻¹' ({(0:ℝ)} ×ˢ (univ : Set (ℝ × ℝ))) := by
    ext v; simp [splitAxes_apply]
  rw [ae_iff,he,splitAxes_preserve.measure_preimage
    (((measurableSet_singleton (0:ℝ)).prod MeasurableSet.univ).nullMeasurableSet),
    Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]

theorem axis_ac : (Measure.map (fun x : V => x 0) volume) ≪ volume := by
  have hm : Measurable (fun x : V => x 0) := by fun_prop
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  have he : (fun x : V => x 0) ⁻¹' s = splitAxes ⁻¹' (s ×ˢ (univ : Set (ℝ × ℝ))) := by
    ext v; simp [splitAxes_apply]
  rw [Measure.map_apply hm hs, he,splitAxes_preserve.measure_preimage
    ((hs.prod MeasurableSet.univ).nullMeasurableSet),Measure.volume_eq_prod,
    Measure.prod_prod,hz,zero_mul]

end Matter
end

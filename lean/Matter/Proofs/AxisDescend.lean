-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Axis

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem circle_descend {g : State} (hm : Measurable g) (hp : lifted circle g) :
    ∃ h : ℝ × V → ℝ, Measurable h ∧ ∀ᵐ p : Phase, g p = h (p.1 0, p.2) := by
  let L := fun (s : ℝ) (w : ℝ × ℝ) => splitAxes.symm (s,w)
  have hL : Measurable (Function.uncurry L) := splitAxes.symm.measurable
  have h0 (s) (w) : L s w 0 = s :=
    congrArg Prod.fst (splitAxes.apply_symm_apply (s,w))
  have h (w : ℝ × ℝ) : ∀ᵐ p : Phase, g p = g (p.1 + L 0 w, p.2) := by
    refine (hp (L 0 w) ?_).mono fun _ he => he.symm
    intro i hi
    have he : i = 0 := Fin.ext (show i.val = 0 by omega)
    subst i
    exact ⟨0,by simpa using h0 0 w⟩
  have hm₁ : Measurable (fun z : (ℝ × ℝ) × Phase => (z.2.1 + L 0 z.1, z.2.2)) := by
    exact ((measurable_fst.comp measurable_snd).add
      (hL.comp (measurable_const.prodMk measurable_fst))).prodMk (measurable_snd.comp measurable_snd)
  have h₁ := (Measure.ae_ae_comm (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure Phase))
    (p := fun w p => g p = g (p.1 + L 0 w, p.2))
    (measurableSet_eq_fun (hm.comp measurable_snd) (hm.comp hm₁))).mp (Eventually.of_forall h)
  have hm₂ : Measurable (fun z : Phase × (ℝ × ℝ) => (L (z.1.1 0) z.2,z.1.2)) :=
    (hL.comp (show Measurable (fun z : Phase × (ℝ × ℝ) => (z.1.1 0,z.2)) by fun_prop)).prodMk
      (measurable_snd.comp measurable_fst)
  have h₂ : ∀ᵐ w : ℝ × ℝ, ∀ᵐ p : Phase, g p = g (L (p.1 0) w,p.2) := by
    apply (Measure.ae_ae_comm (p := fun p w => g p = g (L (p.1 0) w,p.2))
      (measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp hm₂))).mp
    filter_upwards [h₁] with p hp
    let z := (splitAxes p.1).2
    filter_upwards [(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae hp]
      with w hw
    have he : p.1 + L 0 (w + -z) = L (p.1 0) w := by
      apply splitAxes.injective
      have he' (x y : V) : splitAxes (x+y) = splitAxes x + splitAxes y := by
        simp only [splitAxes_apply, PiLp.add_apply, Prod.mk_add_mk]
      rw [he', show splitAxes (L 0 (w + -z)) = (0,w + -z) from splitAxes.apply_symm_apply _,
        show splitAxes (L (p.1 0) w) = (p.1 0,w) from splitAxes.apply_symm_apply _]
      exact Prod.ext (by simp [splitAxes_apply]) (show z + (w + -z) = w by abel)
    exact hw.trans (by rw [he])
  obtain ⟨w,hw⟩ := h₂.exists
  refine ⟨fun p => g (L p.1 w,p.2), hm.comp ?_,hw⟩
  exact (hL.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd

end Matter
end

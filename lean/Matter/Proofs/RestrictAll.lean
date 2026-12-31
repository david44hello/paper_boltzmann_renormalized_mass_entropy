-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem kinetic_zero_off {I : Set ℝ} {φ : ℝ × Phase → ℝ}
    (hφ : KineticTest I φ) {z : ℝ × Phase}
    (hz : z ∉ I ×ˢ (univ : Set Phase)) :
    φ z = 0 ∧ along φ z = 0 := by
  have hout : z ∉ tsupport φ := by
    intro h
    exact hz ⟨interior_subset (hφ.2.2 h).1, mem_univ _⟩
  have hclosed : IsClosed (tsupport φ) := isClosed_closure
  have hzero : ∀ᶠ y in 𝓝 z, φ y = 0 := by
    filter_upwards [hclosed.isOpen_compl.mem_nhds hout] with y hy
    by_contra hne
    exact hy (subset_closure (show y ∈ Function.support φ from hne))
  refine ⟨hzero.self_of_nhds, ?_⟩
  let c : ℝ → ℝ × Phase :=
    fun h => (z.1 + h, z.2.1 + h • z.2.2, z.2.2)
  have hc : Continuous c := by
    unfold c
    fun_prop
  have hc0 : c 0 = z := by
    simp [c]
  have ht : Tendsto c (𝓝 0) (𝓝 z) := by
    simpa only [hc0] using hc.tendsto (0 : ℝ)
  have heq : (fun h => φ (c h)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) :=
    ht.eventually hzero
  change deriv (fun h => φ (c h)) 0 = 0
  rw [heq.deriv_eq]
  simp

theorem restrict_univ {Ω : Region} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B univ F) (P : ℝ) :
    Solution Ω B (Icc 0 P) F := by
  have hS : Icc (0 : ℝ) P ×ˢ (univ : Set Phase) ⊆
      (univ : Set ℝ) ×ˢ (univ : Set Phase) := by
    intro z _
    exact ⟨mem_univ _, mem_univ _⟩
  have hμ : (volume : Measure (ℝ × Phase)).restrict (Icc 0 P ×ˢ univ) ≤
      volume.restrict ((univ : Set ℝ) ×ˢ (univ : Set Phase)) :=
    Measure.restrict_mono hS le_rfl
  refine {
    measurable := sol.measurable.mono_measure hμ
    periodicLift := fun t _ => sol.periodicLift t (mem_univ t)
    nonneg := fun t _ => sol.nonneg t (mem_univ t)
    integrable := fun t _ => sol.integrable t (mem_univ t)
    continuous := fun t _ =>
      (sol.continuous t (mem_univ t)).mono_left
        (nhdsWithin_mono t (subset_univ _))
    rates := ?_
    equation := ?_
  }
  · intro b
    exact ⟨ae_mono hμ (sol.rates b).1, (sol.rates b).2.mono_set hS⟩
  · intro β hβ φ hφ
    have htest : KineticTest univ φ := by
      refine ⟨hφ.1, hφ.2.1, ?_⟩
      rw [interior_univ]
      intro z _
      exact ⟨mem_univ _, mem_univ _⟩
    have heq := sol.equation β hβ φ htest
    have hfull : (univ : Set ℝ) ×ˢ (univ : Set Phase) =
        (univ : Set (ℝ × Phase)) := by
      ext z
      simp
    rw [hfull, Measure.restrict_univ] at heq
    rw [← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
    refine Eq.trans ?_ heq
    apply integral_congr_ae
    refine Eventually.of_forall ?_
    intro z
    by_cases hz : z ∈ Icc (0 : ℝ) P ×ˢ (univ : Set Phase)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨hval, halong⟩ := kinetic_zero_off hφ hz
      simp [hval, halong]

end Matter
end

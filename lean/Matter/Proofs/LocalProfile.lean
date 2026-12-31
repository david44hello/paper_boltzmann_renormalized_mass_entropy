-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ProfileMoment
public import Matter.Proofs.BrickSets
public import Matter.Proofs.BrickTranslate
public import Matter.Proofs.LineRegularity

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

lemma eq_by_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f g : α × β → ℝ}
    (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ t ∂μ, ∀ᵐ p ∂ν, f (t,p) = g (t,p)) : f =ᵐ[μ.prod ν] g := by
  have hf' := hf.ae_eq_mk
  have hg' := hg.ae_eq_mk
  refine hf'.trans (EventuallyEq.trans ?_ hg'.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2
  filter_upwards [Measure.ae_ae_of_ae_prod hf', Measure.ae_ae_of_ae_prod hg', h] with u hu hu' hh
  filter_upwards [hu,hu',hh] with p hp hp' heq
  exact hp.symm.trans (heq.trans hp')

lemma local_lift {g : State} (hi : Integrable g (phase circle)) (hp : lifted circle g) (T : ℝ) :
    LocallyIntegrableOn (fun z : SpaceTime => g z.2) (Icc 0 T ×ˢ univ) volume := by
  let H := fun z : SpaceTime => g z.2
  have hbase : Integrable H (timePhase circle 0 T) := by
    letI : SFinite (phase circle) := by unfold phase circle space; infer_instance
    exact hi.comp_snd (volume.restrict (Icc 0 T))
  intro p _
  let k : Lattice := fun i => ⌊p.2.1 i⌋
  let u := grid k
  let S := fun j => cylinder T {x | x-u ∈ cellBox j}
  refine ⟨⋃ j, S j, ?_, integrableOn_finite_iUnion.mpr ?_⟩
  · have hc (i : Fin 3) : Continuous (fun z : SpaceTime => (z.2.1-u) i) := by fun_prop
    have he (i : Fin 3) : (p.2.1-u) i ∈ Ioo (-1:ℝ) 1 := by
      change p.2.1 i - (⌊p.2.1 i⌋:ℝ) ∈ Ioo (-1:ℝ) 1
      constructor <;> linarith [Int.floor_le (p.2.1 i),Int.lt_floor_add_one (p.2.1 i)]
    have hh : ∀ᶠ z in 𝓝 p, ∀ i : Fin 3, (z.2.1-u) i ∈ Ioo (-1:ℝ) 1 :=
      eventually_all.mpr fun i => (hc i).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (he i))
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with z hz hz'
    have hb : z.2.1-u ∈ bigBox := fun i => Ioo_subset_Ico_self (hz' i)
    rw [← brick_sets.2.2] at hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨j,hz.1,hj,mem_univ _⟩
  intro j
  let a := u + move j
  have ha : ∀ i : Fin 3, ∃ m : ℤ, a i = m := by
    intro i
    obtain ⟨z,hz⟩ := brick_move j i
    refine ⟨k i + z,?_⟩
    change (k i : ℝ) + move j i = _
    rw [hz, Int.cast_add]
  have hm : MeasurePreserving (shift a) (volume : Measure SpaceTime) volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((measurePreserving_add_right (volume : Measure V) a).prod (MeasurePreserving.id volume))
  have hs : shift a ⁻¹' S j = cylinder T cube := by
    ext z
    have hx : z.2.1 + a - u - move j = z.2.1 := by unfold a; abel
    simp [S,shift,cylinder,cellBox,hx]
  have ht : volume.restrict (cylinder T cube) = timePhase circle 0 T := by
    unfold cylinder timePhase phase circle space
    simp only [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  have hv := hm.restrict_preimage_emb (shift_embedding a) (S j)
  rw [hs,ht] at hv
  apply (hv.integrable_comp_emb (shift_embedding a)).mp
  have hle : phase circle ≤ (volume : Measure Phase) := Measure.prod_mono
    (show space circle ≤ (volume : Measure V) from Measure.restrict_le_self) le_rfl
  have he : ∀ᵐ p ∂phase circle, g (p.1+a,p.2) = g p := ae_mono hle (hp a (fun i _ => ha i))
  letI : SFinite (phase circle) := by unfold phase circle space; infer_instance
  have he' : ∀ᵐ p ∂phase circle, g p = g (p.1+a,p.2) := he.mono fun _ hh => hh.symm
  exact hbase.congr (Measure.quasiMeasurePreserving_snd.ae he')

lemma local_steady {F : Trajectory} {T : ℝ} (sol : Solution circle hard (Icc 0 T) F)
    (ht : 0 ≤ T) (st : Steady F) :
    LocallyIntegrableOn (Function.uncurry F) (Icc 0 T ×ˢ univ) volume := by
  have hp := sol.periodicLift 0 (left_mem_Icc.mpr ht)
  have hi := sol.integrable 0 (left_mem_Icc.mpr ht)
  refine LocallyIntegrableOn.congr ?_ (local_lift hi hp T)
  have hm := sol.measurable.aemeasurable
  rw [← whole_volume] at hm ⊢
  letI : SFinite (phase .whole) := by change SFinite (volume : Measure Phase); infer_instance
  exact eq_by_sections (measurable_lift hp hi).aestronglyMeasurable.comp_snd.aemeasurable hm
    (Eventually.of_forall fun t => (st t).symm)

end Slab

end Matter
end

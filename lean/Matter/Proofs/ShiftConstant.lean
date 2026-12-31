-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem drift_constant {f : State} (hm : AEMeasurable f)
    (hs : ∀ a, ∀ᵐ p, f (drift a p) = f p) :
    ∃ g : Gas, ∀ᵐ p, f p = g p.2 := by
  let F := hm.mk f
  have hF : Measurable F := hm.measurable_mk
  have he : f =ᵐ[volume] F := hm.ae_eq_mk
  have hD : ∀ᵐ z ∂(volume : Measure V).prod (volume : Measure Phase),
      F (drift z.1 z.2) = F z.2 := by
    have hc : Continuous (fun z : V × Phase => drift z.1 z.2) := by unfold drift; fun_prop
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hF.comp hc.measurable)
      (hF.comp measurable_snd))).2
    refine ae_of_all _ fun a => ?_
    have ha : MeasurePreserving (drift a) volume volume :=
      (measurePreserving_add_right volume a).prod (MeasurePreserving.id volume)
    filter_upwards [ha.quasiMeasurePreserving.ae he,hs a,he] with p h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)
  have hi : ∀ᵐ z ∂(volume : Measure Phase).prod (volume : Measure V),
      F (z.2,z.1.2) = F z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      (hF.comp measurable_fst))).2
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hD)] with p hp
    filter_upwards [(measurePreserving_add_right volume (-p.1)).quasiMeasurePreserving.ae hp]
      with x hx
    simpa [drift] using hx
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hi)).exists
  refine ⟨fun v => F (x,v),?_⟩
  filter_upwards [he,hx] with p hp hp'
  exact hp.trans hp'.symm

theorem constant_vanish {g : Gas} (hi : Integrable (fun p : Phase => g p.2)) :
    ∀ᵐ p : Phase, g p.2 = 0 := by
  have hh : ∀ᵐ v : V, g v = 0 := by
    filter_upwards [hi.prod_left_ae] with v hv
    rcases integrable_const_iff.mp hv with h|h
    · exact h
    · have ht := measure_lt_top (volume : Measure V) univ
      rw [measure_univ_of_isAddLeftInvariant] at ht
      exact False.elim (lt_irrefl _ ht)
  exact Measure.quasiMeasurePreserving_snd.ae hh
end Matter
end

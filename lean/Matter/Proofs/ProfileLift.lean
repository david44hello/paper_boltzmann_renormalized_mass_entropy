-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.AxisCube
public import Matter.Proofs.AxisDescend
public import Matter.Proofs.FreeLift
public import Matter.Proofs.ToLines

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

/-! # Passing to a Borel representative in one coordinate -/

abbrev Field := ℝ × V → ℝ
def toProfile (h : Field) : Profile := fun x v => ENNReal.ofReal (h (x,v))
def liftField (h : Field) : State := fun p => h (p.1 0,p.2)

structure Represents (F : Trajectory) (h : Field) : Prop where
  measurable : Measurable h
  nn : ∀ p, 0 ≤ h p
  equal : ∀ t, F t =ᵐ[volume] liftField h

variable {F : Trajectory} {h : Field}

lemma Represents.borel (rep : Represents F h) : Borel (toProfile h) :=
  rep.measurable.ennreal_ofReal

lemma lift_meas (h : Field) (hm : Measurable h) : Measurable (liftField h) :=
  hm.comp (show Measurable (fun p : Phase => (p.1 0,p.2)) by fun_prop)

lemma from_axis {P : ℝ → Prop} (hP : ∀ᵐ x : V, P (x 0)) : ∀ᵐ s : ℝ, P s := by
  have hs := splitAxes_preserve.symm splitAxes
  have he : ∀ᵐ p : ℝ × (ℝ × ℝ), P p.1 := by
    filter_upwards [hs.quasiMeasurePreserving.ae hP] with p hp
    have hi : splitAxes.symm p 0 = p.1 := congrArg Prod.fst (splitAxes.apply_symm_apply p)
    rwa [← hi]
  filter_upwards [Measure.ae_ae_of_ae_prod he] with s hs'
  exact hs'.exists.choose_spec

lemma field_exists (sol : Solution circle hard univ F) (st : Steady F) :
    ∃ h, Represents F h := by
  have hp := sol.periodicLift 0 (mem_univ _)
  have hm := measurable_lift hp (sol.integrable 0 (mem_univ _))
  let g := hm.mk (F 0)
  have he : F 0 =ᵐ[volume] g := hm.ae_eq_mk
  have hg : lifted circle g := by
    intro u hu
    have hmp : MeasurePreserving (fun p : Phase => (p.1+u,p.2)) volume volume :=
      (measurePreserving_add_right (volume : Measure V) u).prod (MeasurePreserving.id volume)
    filter_upwards [hp u hu,he,hmp.quasiMeasurePreserving.ae he] with p hp' he' hs
    exact hs.symm.trans (hp'.trans he')
  obtain ⟨h,hh,hx⟩ := circle_descend hm.measurable_mk hg
  refine ⟨fun p => max (h p) 0, hh.max measurable_const, fun p => le_max_right _ _, ?_⟩
  intro t
  filter_upwards [st t,he,hx,sol.nonneg 0 (mem_univ _)] with p ht he' hx' hn
  change F t p = max (h (p.1 0,p.2)) 0
  change g p = h (p.1 0,p.2) at hx'
  rw [ht,← hx',← he',max_eq_left hn]

lemma Represents.periodic (rep : Represents F h) (sol : Solution circle hard univ F)
    (n : ℤ) : ∀ᵐ s : ℝ, ∀ᵐ v : V, h (s,v) = h (s+n,v) := by
  let u : V := EuclideanSpace.single 0 (n:ℝ)
  have hu : u 0 = n := by simp [u]
  have hp := sol.periodicLift 0 (mem_univ _) u (by
    intro i hi
    have he : i = 0 := Fin.ext (show i.val = 0 by omega)
    exact ⟨n,by rwa [he]⟩)
  have hmp : MeasurePreserving (fun p : Phase => (p.1+u,p.2)) volume volume :=
    (measurePreserving_add_right (volume : Measure V) u).prod (MeasurePreserving.id volume)
  have he : ∀ᵐ p : Phase, h (p.1 0,p.2) = h (p.1 0+n,p.2) := by
    filter_upwards [hp,rep.equal 0,hmp.quasiMeasurePreserving.ae (rep.equal 0)] with p hp' h0 hs
    change F 0 (p.1+u,p.2) = h ((p.1+u) 0,p.2) at hs
    rw [hp', h0] at hs
    simpa [liftField, hu] using hs
  exact from_axis (P := fun s => ∀ᵐ v, h (s,v) = h (s+n,v)) (Measure.ae_ae_of_ae_prod he)

end Slab

end Matter
end

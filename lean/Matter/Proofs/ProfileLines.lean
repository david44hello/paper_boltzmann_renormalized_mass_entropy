-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LineValues

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {F : Trajectory} {h : Field}

def GoodSection (h : Field) (x : ℝ) : Prop :=
  x ∈ Icc (-1:ℝ) 2 → endpoint (toProfile h) x ∧ ∀ᵐ v, valueOnLine h x v = h (x,v)

lemma Represents.good (rep : Represents F h) (sol : Solution circle hard univ F)
    (st : Steady F) (lin : LinearTraces) (med : Medium (-1) 2 (toProfile h)) :
    ∀ᵐ x, GoodSection h x := by
  have he : ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 2), ∀ᵐ v, valueOnLine h x v = h (x,v) := by
    apply (Measure.ae_ae_comm (p := fun x v => valueOnLine h x v = h (x,v))
      (measurableSet_eq_fun rep.value_meas rep.measurable)).mpr
    filter_upwards [rep.regular sol st lin] with v hv
    obtain ⟨_,l,hl,hs⟩ := hv
    filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with x hx hx'
    exact (identify_line h hl hs hx').trans hx.1
  have hm := ae_lt_top (moment_meas rep.borel) med.first
  unfold GoodSection
  rw [← ae_restrict_iff' measurableSet_Icc]
  filter_upwards [med.dens_ae,hm,he] with x hx hm' he'
  exact ⟨⟨hx,hm'.ne⟩,he'⟩

lemma moving_profile {v : V} {l : ℝ → ℝ} (hc : v 0 ≠ 0)
    (med : Medium (-1) 2 (toProfile h)) (hl : AbsolutelyContinuousOnInterval l (-1) 2)
    (hs : ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 2), l x = h (x,v) ∧ HasDerivAt l (fieldRhs h x v) x) :
    Moving (-1) 2 (v 0) (fun z => frequency (toProfile h) z v)
      (gainV (toProfile h) (toProfile h) v) l := by
  let f := toProfile h
  let r := fun z => frequency f z v
  let p := gainV f f v
  have hr : IntervalIntegrable r volume (-1) 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 2)).mpr (med.freq_int v)
  have hd : ∀ᵐ x ∂volume.restrict (uIcc (-1:ℝ) 2),
      HasDerivAt l ((p x - r x * l x)/v 0) x := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2)]
    filter_upwards [hs] with x hx
    rw [hx.1]
    exact hx.2
  refine ⟨hr,?_,hl,hd⟩
  have hi := (hl.intervalIntegrable_deriv.const_mul (v 0)).add
    (hr.mul_continuousOn hl.continuousOn)
  rw [intervalIntegrable_iff'] at hi ⊢
  refine hi.congr ?_
  filter_upwards [hd] with x hx
  change v 0 * deriv l x + r x * l x = p x
  rw [hx.deriv, mul_div_cancel₀ _ hc, sub_add_cancel]

lemma Represents.lines (rep : Represents F h) (sol : Solution circle hard univ F)
    (st : Steady F) (lin : LinearTraces) (med : Medium (-1) 2 (toProfile h)) :
    LineData (toProfile h) := by
  refine ⟨GoodSection h,rep.good sol st lin med,fun x hx hg => (hg hx).1,?_⟩
  intro a b ha hab hb hga hgb
  have ha' : a ∈ Icc (-1:ℝ) 2 := ⟨ha,hab.le.trans hb⟩
  have hb' : b ∈ Icc (-1:ℝ) 2 := ⟨ha.trans hab.le,hb⟩
  filter_upwards [rep.regular sol st lin, rep.gain_finite sol, (hga ha').2, (hgb hb').2]
    with v hv hg hva hvb
  obtain ⟨hc,l,hl,hs⟩ := hv
  have he : ∀ x, x = a ∨ x = b → l x = h (x,v) := by
    rintro x (rfl|rfl)
    · exact (identify_line h hl hs ha').symm.trans hva
    · exact (identify_line h hl hs hb').symm.trans hvb
  have h1 := he (startAt a b v) (by unfold startAt; split <;> simp)
  have h2 := he (endAt a b v) (by unfold endAt; split <;> simp)
  have hm := moving_profile hc med hl hs
  have hsub : uIcc (startAt a b v) (endAt a b v) ⊆ uIcc (-1:ℝ) 2 := by
    rw [segment hab.le,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2)]
    exact Icc_subset_Icc ha hb
  refine ⟨l,⟨flight_direction hab.le hc,hm.restrict hsub,ae_restrict_of_ae hg,?_,
    ENNReal.ofReal_ne_top⟩,?_,?_⟩
  · rw [h1,toProfile,ENNReal.toReal_ofReal (rep.nn _)]
  · have hle := ae_mono (Measure.restrict_mono (Icc_subset_Icc ha hb)
      (le_refl (volume : Measure ℝ)))
    filter_upwards [hs.filter_mono hle] with x hx
    rw [hx.1]
    rfl
  · rw [h2]
    rfl

theorem lines_from_linear (lin : LinearTraces) : ToLines := by
  intro F sol st he
  obtain ⟨h,rep⟩ := field_exists sol st
  have hm := rep.medium sol he
  refine ⟨toProfile h,hm,rep.lines sol st lin hm,?_,rep.count_eq sol⟩
  have hp := rep.periodic sol 2
  norm_num at hp
  filter_upwards [hp] with x hx
  exact hx.mono fun v hv => congrArg ENNReal.ofReal hv

end Slab

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.SlabLines

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b : ℝ} {f u : Profile} {v : V} {l : ℝ → ℝ}

/-- The endpoint flux and the loss of the particles entering from outside.
The last assertion propagates equality at exit back along the line. -/
structure Outflow (a b : ℝ) (f u : Profile) (v : V) : Prop where
  bound : u (endAt a b v) v ≤ f (endAt a b v) v
  balance : ENNReal.ofReal |v 0| * u (endAt a b v) v +
        (∫⁻ x in Icc a b, rate (f x) v * u x v) =
      ENNReal.ofReal |v 0| * f (startAt a b v) v +
        ∫⁻ x in Icc a b, tagged (f x) (u x) v
  equality : ENNReal.ofReal |v 0| * u (endAt a b v) v =
      ENNReal.ofReal |v 0| * f (endAt a b v) v →
    ∀ᵐ x ∂volume.restrict (Icc a b), f x v = u x v

lemma smaller_motion (h : Medium a b f) (hu : Borel u)
    (hl : Motion a b f f v l)
    (ht : ∀ᵐ x ∂volume.restrict (Icc a b), tagged (f x) (u x) v ≤ tagged (f x) (f x) v) :
    ∃ k, Motion a b f u v k ∧
      (0 ≤ᵐ[volume.restrict (uIcc (startAt a b v) (endAt a b v))]
        fun x => gainV f f v x - gainV f u v x) := by
  have hn : ∀ᵐ x ∂volume.restrict (Icc a b), gainV f u v x ≤ gainV f f v x := by
    filter_upwards [hl.finite,ht] with x hx hx'
    exact ENNReal.toReal_mono hx hx'
  have hi := (intervalIntegrable_iff').mp hl.equation.gain
  rw [segment h.ordered] at hi
  have hq : IntervalIntegrable (gainV f u v) volume (startAt a b v) (endAt a b v) := by
    rw [intervalIntegrable_iff',segment h.ordered]
    refine hi.mono' ((tagged_meas h.meas hu).at_v v).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ gainV f u v x from ENNReal.toReal_nonneg)]
    exact hx
  obtain ⟨k,hk,hka,hkd⟩ := flight_ode hl.follows.ne _ _ hl.equation.rate hq (l (startAt a b v))
  refine ⟨k,⟨hl.follows,⟨hl.equation.rate,hq,hk,hkd⟩,?_,hka.trans hl.initial,hl.initial_fin⟩,?_⟩
  · filter_upwards [ht,hl.finite] with x hx he
    exact ne_top_of_le_ne_top he hx
  · rw [segment h.ordered]
    exact hn.mono fun _ hx => sub_nonneg.mpr hx

lemma outflow_of_fixed (h : Medium a b f) (hu : Borel u)
    (he : ∀ x v, u x v = advance a b (frequency f) f u x v)
    (tr : Trace a b f v)
    (ht : ∀ᵐ x ∂volume.restrict (Icc a b), tagged (f x) (u x) v ≤ tagged (f x) (f x) v) :
    Outflow a b f u v := by
  obtain ⟨l,hl,hx,he'⟩ := tr
  obtain ⟨k,hk,hp⟩ := smaller_motion h hu hl ht
  let d := fun x => l x - k x
  have hd := hl.equation.sub hk.equation
  have hi : 0 ≤ d (startAt a b v) := by unfold d; rw [hl.initial,hk.initial,sub_self]
  have hn (x) (hxx : x ∈ Icc a b) : 0 ≤ d x :=
    hd.nonneg hl.follows hp hi (by rwa [segment h.ordered])
  have hu' (x) (hxx : x ∈ Icc a b) : u x v = ENNReal.ofReal (k x) :=
    (he x v).trans (hk.step h x hxx).symm
  have hb := end_in h.ordered v
  constructor
  · rw [hu' _ hb,he']
    exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp (hn _ hb))
  · rw [hu' _ hb, ← hk.flux h]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hxx
    rw [hu' _ hxx]
  intro eq
  rw [hu' _ hb,he',← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (abs_nonneg _)] at eq
  have hlb := hl.positive h.ordered _ hb
  have hkb := hk.positive h.ordered _ hb
  have heq := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at heq
  have heq' := mul_left_cancel₀ (abs_ne_zero.mpr hl.follows.ne) heq
  filter_upwards [hx,ae_restrict_mem measurableSet_Icc] with x h1 h2
  have hi' : x ∈ uIcc (startAt a b v) (endAt a b v) := by rwa [segment h.ordered]
  have hs := uIcc_subset_uIcc_right hi'
  have hlo := (hd.restrict hs).lower (hl.follows.right hi')
    (hp.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)))
  dsimp only at hlo
  rw [heq', sub_self] at hlo
  have hle : d x ≤ 0 := nonpos_of_mul_nonpos_left hlo (Real.exp_pos _)
  have hzero : l x - k x = 0 := le_antisymm hle (hn x h2)
  rw [h1,hu' x h2,sub_eq_zero.mp hzero]

theorem incoming_outflow (h : Medium a b f) (tr : ∀ᵐ v, Trace a b f v) :
    ∀ᵐ v, Outflow a b f (incoming a b f) v := by
  have hm := incoming_meas a b h.meas
  filter_upwards [tr,(incoming_le h tr).tag h.meas hm] with v hv ht
  exact outflow_of_fixed h hm (incoming_fixed a b h.meas) hv ht

end Slab

end Matter
end

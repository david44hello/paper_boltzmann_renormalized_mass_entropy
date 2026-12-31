-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.FluxTotal

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b x : ℝ} {f : Profile}

lemma entry_join (hf : Borel f) (a x b : ℝ) :
    entryFlux a x f + entryFlux x b f = entryFlux x x f + entryFlux a b f := by
  have hm (p q : ℝ) : Measurable (fun v => ENNReal.ofReal |v 0| * f (startAt p q v) v) :=
    (show Measurable (fun v : V => ENNReal.ofReal |v 0|) by fun_prop).mul (hf.at_start p q)
  unfold entryFlux
  rw [← lintegral_add_left (hm a x), ← lintegral_add_left (hm x x)]
  apply lintegral_congr_ae
  filter_upwards with v
  unfold startAt
  split
  · exact add_comm _ _
  · rfl

lemma exit_join (hf : Borel f) (a x b : ℝ) :
    exitFlux a x f + exitFlux x b f = entryFlux x x f + exitFlux a b f := by
  rw [add_comm]
  exact entry_join hf b x a

theorem Balanced.join (left : Balanced a x f) (right : Balanced x b f)
    (hf : Borel f) (ha : endpoint f a) (hx : endpoint f x) (hb : endpoint f b)
    (hl : a ≤ x) (hr : x ≤ b) : Balanced a b f := by
  have hc := ENNReal.cancel_of_ne (entry_finite hf hx hx)
  constructor
  · apply hc
    rw [← entry_join hf, ← exit_join hf]
    exact add_le_add left.flux right.flux
  intro hle
  have hsum := add_le_add (le_refl (entryFlux x x f)) hle
  rw [← entry_join hf, ← exit_join hf] at hsum
  have hleft : exitFlux a x f ≤ entryFlux a x f := by
    apply ENNReal.cancel_of_ne (entry_finite hf hx hb)
    rw [add_comm,add_comm (entryFlux x b f)]
    exact (add_le_add le_rfl right.flux).trans hsum
  have hright : exitFlux x b f ≤ entryFlux x b f := by
    apply ENNReal.cancel_of_ne (entry_finite hf ha hx)
    exact (add_le_add left.flux le_rfl).trans hsum
  have hfin := ENNReal.add_ne_top.mpr ⟨left.exact_count hleft,right.exact_count hright⟩
  refine ne_top_of_le_ne_top hfin ?_
  have he : Icc a b = Icc a x ∪ Icc x b := by
    ext y
    simp only [mem_Icc,mem_union]
    constructor
    · rintro ⟨h1,h2⟩
      rcases le_total y x with h|h
      · exact .inl ⟨h1,h⟩
      · exact .inr ⟨h,h2⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨h1,h2.trans hr⟩
      · exact ⟨hl.trans h1,h2⟩
  unfold lossSum
  rw [he]
  exact lintegral_union_le _ _ _

lemma Balanced.closed (h : Balanced a b f) (he : f a =ᵐ[volume] f b) :
    lossSum a b f f ≠ ⊤ := by
  apply h.exact_count
  apply lintegral_mono_ae
  filter_upwards [he] with v hv
  unfold startAt endAt
  split <;> rw [hv]

lemma Medium.subinterval (h : Medium a b f) {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    Medium p q f := by
  have hs := Icc_subset_Icc hp hq
  exact ⟨hpq,h.meas,ne_top_of_le_ne_top h.total (lintegral_mono_set hs),
    ne_top_of_le_ne_top h.first (lintegral_mono_set hs)⟩

end Slab

end Matter
end

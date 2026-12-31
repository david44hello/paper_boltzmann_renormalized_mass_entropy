-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.FluxJoin
public import Matter.Proofs.ShortMass
public import Matter.Proofs.IntervalChain

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

/-- Good spatial sections have finite first moments, and yield scalar
line representatives with the prescribed endpoint values. -/
def LineData (f : Profile) : Prop :=
  ∃ P : ℝ → Prop, (∀ᵐ x, P x) ∧
    (∀ x ∈ Icc (-1:ℝ) 2, P x → endpoint f x) ∧
    ∀ x y, -1 ≤ x → x < y → y ≤ 2 → P x → P y → ∀ᵐ v, Trace x y f v

theorem slab_count {f : Profile} (h : Medium (-1) 2 f) (hd : LineData f)
    (hp : ∀ᵐ x, f x =ᵐ[volume] f (x+2)) :
    lossSum 0 1 f f ≠ ⊤ := by
  obtain ⟨P,good,fin,tr⟩ := hd
  obtain ⟨δ,hδ,hthin⟩ := thin_limit
  obtain ⟨r,hr,light⟩ := light_segments (density f) h.dens_int hδ
  have hg : ∀ᵐ x : ℝ, P (x+2) := (measurePreserving_add_right volume (2:ℝ)).quasiMeasurePreserving.ae good
  have hsec : ∃ a : ℝ, a ∈ Ioo (-1:ℝ) 0 ∧ P a ∧ P (a+2) ∧ f a =ᵐ[volume] f (a+2) := by
    by_contra hc
    have hz : volume (Ioo (-1:ℝ) 0) = 0 := by
      have hint : ∀ᵐ x : ℝ, x ∉ Ioo (-1 : ℝ) 0 := by
        filter_upwards [good,hg,hp] with x hx hx' hh hin
        exact hc ⟨x,hin,hx,hx',hh⟩
      simpa only [not_not, setOf_mem_eq] using ae_iff.mp hint
    rw [Real.volume_Ioo] at hz
    norm_num at hz
  obtain ⟨a,⟨ha,hb⟩,pa,pb,he⟩ := hsec
  have hleft : -1 ≤ a := ha.le
  have hright : a + 2 ≤ 2 := by linarith
  have hbalance : Balanced a (a+2) f := by
    apply partition_step (show a < a+2 by linarith) r hr P good pa pb
      (fun x y => Balanced x y f)
    · intro x y h1 h2 h3 px py hs
      have hl := hleft.trans h1
      have hu := h3.trans hright
      have ht := hthin x y f (h.subinterval hl h2.le hu) (light x y hl h2.le hu hs)
      exact ht.balanced (fin x ⟨hl,h2.le.trans hu⟩ px)
        (fin y ⟨hl.trans h2.le,hu⟩ py) (tr x y hl h2 hu px py)
    · intro x y z h1 h2 h3 h4 px py pz l r
      have hl := hleft.trans h1
      have hu := h4.trans hright
      exact l.join r h.meas (fin x ⟨hl,(h2.trans h3).le.trans hu⟩ px)
        (fin y ⟨hl.trans h2.le,h3.le.trans hu⟩ py)
        (fin z ⟨hl.trans (h2.trans h3).le,hu⟩ pz) h2.le h3.le
  exact ne_top_of_le_ne_top (hbalance.closed he)
    (lintegral_mono_set (Icc_subset_Icc hb.le (by linarith : (1:ℝ) ≤ a+2)))

end Slab

end Matter
end

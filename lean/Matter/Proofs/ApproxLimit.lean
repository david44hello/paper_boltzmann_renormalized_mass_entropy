-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxTime
public import Matter.Proofs.ApproxIdentify

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

def U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
instance : U.NeBot := by unfold U; infer_instance
theorem U_le : U ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

def Limits (g : Gas) (J : ℝ → ℝ) (ν : ℝ → P) : Prop :=
  ∀ t ≥ 0, Tendsto (fun n => F g J n t) U (𝓝 (ν t))

variable {g : Gas} {J : ℝ → ℝ} {ν : ℝ → P}

theorem choose_limits (hg : Initial g) (hj : Injection J) : ∃ ν, Limits g J ν := by
  have h (t : ℝ) (ht : 0 ≤ t) : ∃ μ : P, Tendsto (fun n => F g J n t) U (𝓝 μ) := by
    obtain ⟨K,hk,he⟩ := slice_compact hg hj t
    have hm : ∀ᶠ n in U, F g J n t ∈ K := by
      filter_upwards [(tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)).filter_mono
        U_le] with n hn
      exact he n hn t ⟨ht,le_rfl⟩
    obtain ⟨μ,_,hμ⟩ := hk.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map
      (fun n => F g J n t)) hm
    exact ⟨μ,hμ⟩
  choose! ν hn using h
  exact ⟨ν,hn⟩

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {s : ι → ℝ} {x T : ℝ}

theorem clock_J (hj : Injection J) (g : Gas) (hn : Tendsto n l atTop)
    (hs : Tendsto s l (𝓝 x)) (hs0 : ∀ᶠ i in l, 0 ≤ s i) (hx : 0 ≤ x) :
    Tendsto (fun i => J (stamp (mesh g J (n i)) (s i))) l (𝓝 (J x)) := by
  refine (hj.1 x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨clock_tend g J hn hs hs0,?_⟩)
  exact hs0.mono fun i hi => (stamp_bounds (mesh_pos _ _ _) hi).1

theorem joint (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (hn : Tendsto n l U) (hs : Tendsto s l (𝓝 x))
    (hm : ∀ᶠ i in l, s i ∈ Icc 0 T) (hx : x ∈ Icc 0 T) :
    Tendsto (fun i => F g J (n i) (s i)) l (𝓝 (ν x)) := by
  have ht := hn.mono_right U_le
  have hT := (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop T)
  obtain ⟨K,hk,hK⟩ := slice_compact hg hj T
  refine by_probes hk ?_ ?_
  · filter_upwards [hT,hm] with i hi hi' using hK _ hi _ hi'
  intro φ C hf
  obtain ⟨B,hb⟩ := obs_bound hg hj hf T
  have h0 : ∀ᶠ i in l, 0 ≤ s i := hm.mono fun i hi => hi.1
  have h0' : ∀ᶠ _i in l, 0 ≤ x := Eventually.of_forall fun _ => hx.1
  have h1 := clock_tend g J ht hs h0
  have h2 := clock_tend g J ht tendsto_const_nhds h0'
  have h3 := clock_J hj g ht hs h0 hx.1
  have h4 := clock_J hj g ht tendsto_const_nhds h0' hx.1
  have hsmall := ((h3.sub h4).const_mul (φ 0)).abs.add (((h1.sub h2).abs).const_mul B)
  simp only [sub_self,mul_zero,abs_zero,add_zero] at hsmall
  have he : Tendsto (fun i => observation φ (F g J (n i) (s i)) -
      observation φ (F g J (n i) x)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [hT,hm] with i hi hi' using hb (n i) hi (s i) hi' x hx
  have hh : Tendsto (fun i => observation φ (F g J (n i) x)) l (𝓝 (observation φ (ν x))) :=
    (obs_cont hf).continuousAt.tendsto.comp ((hν x hx.1).comp hn)
  have hall := he.add hh
  simp only [sub_add_cancel,zero_add] at hall
  exact hall

end Approx

end Matter
end

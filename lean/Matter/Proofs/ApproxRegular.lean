-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {g : Gas} {J : ℝ → ℝ} {ν : ℝ → P}

theorem limit_cont {X : Type*} [TopologicalSpace X] [T3Space X] {S : Set ℝ}
    {f : ℕ → ℝ → X} {a : ℝ → X}
    (ht : ∀ x ∈ S, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (U ×ˢ 𝓝[S] x) (𝓝 (a x))) :
    ContinuousOn a S := by
  have hp (x) (hx : x ∈ S) : Tendsto (fun n => f n x) U (𝓝 (a x)) :=
    (ht x hx).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hx⟩))
  intro x hx
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨t,ht',hc,hsub⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨p,hp',q,hq,h⟩ := eventually_prod_iff.mp ((ht x hx).eventually ht')
  filter_upwards [hq,self_mem_nhdsWithin] with y hy hy'
  exact hsub (hc.mem_of_tendsto (hp y hy') (hp'.mono fun i hi => h hi hy))

theorem limit_uniform {S : Set ℝ} (hs : IsCompact S)
    {f : ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    (ht : ∀ x ∈ S, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (U ×ˢ 𝓝[S] x) (𝓝 (a x))) :
    ContinuousOn a S ∧ TendstoUniformlyOn f a U S := by
  have hc := limit_cont ht
  refine ⟨hc, (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_)⟩
  intro x hx
  have hh : Tendsto (fun p : ℕ × ℝ => a p.2) (U ×ˢ 𝓝[S] x) (𝓝 (a x)) :=
    (hc x hx).tendsto.comp tendsto_snd
  exact (Uniform.tendsto_nhds_left.mp hh).uniformity_trans
    (Uniform.tendsto_nhds_right.mp (ht x hx))

theorem weak_cont (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (φ : Gas) (hc : Continuous φ) (hb : ∃ B, ∀ v, |φ v| ≤ B) :
    ContinuousOn (fun t => ∫ v, φ v ∂(ν t : Measure V)) (Ici 0) := by
  obtain ⟨B,hB⟩ := hb
  refine limit_cont (f := fun n t => observation φ (F g J n t)) fun x hx => ?_
  have hp : Continuous (observation φ) :=
    FiniteMeasure.continuous_integral_of_continuous_of_norm_le B hc hB
  refine (hp.tendsto (ν x)).comp (f := fun p : ℕ × ℝ => F g J p.1 p.2) ?_
  have ht : Tendsto (fun p : ℕ × ℝ => p.2) (U ×ˢ 𝓝[Ici 0] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine joint (T := x+1) hg hj hν tendsto_fst ht ?_ ⟨hx,by linarith⟩
  have h0 : ∀ᶠ p : ℕ × ℝ in U ×ˢ 𝓝[Ici 0] x, p.2 ∈ Ici 0 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h0,ht.eventually (gt_mem_nhds (by linarith : x < x+1))] with p hp hu
    using ⟨hp,hu.le⟩

end Approx

end Matter
end

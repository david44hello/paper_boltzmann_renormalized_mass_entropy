-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxRateLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {g φ : Gas} {J : ℝ → ℝ} {ν : ℝ → P} {C T : ℝ}

theorem stamp_converges (hg : Initial g) (hj : Injection J) (hf : Probe φ C)
    (ht : 0 ≤ T) :
    Tendsto (fun n => (∫ t in Icc 0 (stamp (mesh g J n) T), flowRate g J φ n t) -
      ∫ t in Icc 0 T, flowRate g J φ n t) U (𝓝 0) := by
  have hn : Tendsto (fun n => n) U atTop := tendsto_id.mono_right U_le
  have hs := clock_tend g J hn tendsto_const_nhds (Eventually.of_forall fun _ => ht)
  obtain ⟨B,_,hb⟩ := rates_bounded hg hj hf T
  have hu := (hs.sub_const T).abs.const_mul B
  simp only [sub_self, abs_zero,mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop T)]
    with n hT
  have he := stamp_bounds (mesh_pos g J n) ht
  exact time_bound (rate_int g J φ n ht) (hb n hT) ⟨he.1,he.2.1⟩ ⟨ht,le_rfl⟩

theorem balance (hg : Initial g) (hj : Injection J) (hν : Limits g J ν) :
    SourceBalance osc g J (fun t => ν t) := by
  intro φ hφ T ht
  obtain ⟨C,hf⟩ := from_radial hφ
  obtain ⟨hi,hl⟩ := integral_converges (f := flowRate g J φ)
    (a := fun t => weakRate osc φ (ν t)) (fun n => rate_int _ _ _ n ht)
    (joint_rate hg hj hν hf)
  refine ⟨hi,?_⟩
  have hn : Tendsto (fun n => n) U atTop := tendsto_id.mono_right U_le
  have he := (stamp_converges hg hj hf ht).add hl
  simp only [sub_add_cancel,zero_add] at he
  have hc := clock_J hj g hn tendsto_const_nhds (Eventually.of_forall fun _ => ht) ht
  have hh := ((hc.const_mul (φ 0)).const_add (∫ v, φ v * g v)).add (he.const_mul (1/2:ℝ))
  have hobs := (obs_cont hf).continuousAt.tendsto.comp (hν T ht)
  refine tendsto_nhds_unique hobs (hh.congr' ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop T)]
    with n hT
  obtain ⟨_,_,hF⟩ := good_time hg hj (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩) hT
  simp only [Function.comp_apply,observation,hF]
  exact (stamp_sum hg hj hf ht hT).symm

theorem iso_limit (hg : Initial g) (hj : Injection J) (hν : Limits g J ν) (ht : 0 ≤ T) :
    Isotropic (ν T) := by
  intro R
  have hp := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hν T ht) R.continuous
  have hn : Tendsto (fun n => n) U atTop := tendsto_id.mono_right U_le
  have he : (fun n => (F g J n T).map R) =ᶠ[U] fun n => F g J n T := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop T)]
      with n hT
    obtain ⟨hs,_,hF⟩ := good_time hg hj (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩) hT
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map,hF,hs.iso R]
  have h := tendsto_nhds_unique (hp.congr' he) (hν T ht)
  exact congrArg (fun μ : P => (μ : Measure V)) h

theorem initial_limit (hg : Initial g) (hj : Injection J) (hν : Limits g J ν) :
    (ν 0 : Measure V) = law g := by
  let : IsFiniteMeasure (law g) := (initial_state hg hj).fin
  have he : (fun n => F g J n 0) = fun _ => pack (law g) := by
    funext n
    simp [F,path,index,seq]
  have ht := hν 0 le_rfl
  rw [he] at ht
  rw [tendsto_nhds_unique ht tendsto_const_nhds,coe_pack]

end Approx

end Matter
end

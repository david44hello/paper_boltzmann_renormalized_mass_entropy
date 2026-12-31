-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxRegular
public import Matter.Proofs.ApproxKernel

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {g φ : Gas} {J : ℝ → ℝ} {ν : ℝ → P} {C T : ℝ}

theorem joint_rate (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (hf : Probe φ C) (x : ℝ) (hx : x ∈ Icc 0 T) :
    Tendsto (fun p : ℕ × ℝ => flowRate g J φ p.1 p.2) (U ×ˢ 𝓝[Icc 0 T] x)
      (𝓝 (weakRate osc φ (ν x))) := by
  let l := U ×ˢ 𝓝[Icc 0 T] x
  have hn : Tendsto (Prod.fst : ℕ × ℝ → ℕ) l atTop := tendsto_fst.mono_right U_le
  have hm : ∀ᶠ p : ℕ × ℝ in l, p.2 ∈ Icc 0 T := tendsto_snd.eventually self_mem_nhdsWithin
  have ht : ∀ᶠ p : ℕ × ℝ in l, T ≤ p.1 :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop T)
  have hjt := joint hg hj hν (l := l) tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds)
    hm hx
  obtain ⟨K,hK,hk⟩ := pair_compact hg hj T
  have hpair := pair_tends hK (show ∀ᶠ p : ℕ × ℝ in l, pair (F g J p.1 p.2) ∈ K from
    (ht.and hm).mono fun p hp => hk _ hp.1 _ hp.2) hjt
  obtain ⟨hc,B,hb⟩ := kernel_regular hf
  let H := fun n t => ∫ y, Function.uncurry (kernelTest osc φ) y
    ∂(pair (F g J n t) : Measure Phase)
  have hlim : Tendsto (fun p : ℕ × ℝ => H p.1 p.2) l (𝓝 (weakRate osc φ (ν x))) := by
    have h := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le B hc hb hpair
    rw [← rate_weak hf,rate_as_pair hf]
    simpa only [H,pair,coe_pack] using h
  have he : Tendsto (fun p : ℕ × ℝ => flowRate g J φ p.1 p.2 - H p.1 p.2) l (𝓝 0) := by
    have hu := ((scale_zero.comp hn).const_mul C).mul_const ((mass g + J T)^2)
    rw [mul_zero,zero_mul] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [hm,ht] with p hpm hpt
    obtain ⟨hs,hu',he⟩ := good_time hg hj hpm hpt
    let : IsFiniteMeasure (path g J p.1 p.2) := hs.fin
    unfold H pair flowRate
    rw [coe_pack, he, ← rate_as_pair hf]
    exact (rate_error hf _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg hu' 2) (mul_nonneg hf.nn (scale_pos _).le))
  have hend := he.add hlim
  simp only [sub_add_cancel, zero_add] at hend
  exact hend

theorem integral_converges {f : ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    (hf : ∀ n, IntegrableOn (f n) (Icc 0 T)) (ht : ∀ x ∈ Icc 0 T,
      Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (U ×ˢ 𝓝[Icc 0 T] x) (𝓝 (a x))) :
    IntegrableOn a (Icc 0 T) ∧ Tendsto (fun n => ∫ x in Icc 0 T, f n x) U
      (𝓝 (∫ x in Icc 0 T, a x)) := by
  obtain ⟨hc,hu⟩ := limit_uniform isCompact_Icc ht
  have hi : IntegrableOn a (Icc 0 T) := hc.integrableOn_Icc
  refine ⟨hi,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let S := Icc (0:ℝ) T
  let m := (volume.restrict S).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have he : 0 < ε/(m+1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ he] with n hn
  rw [dist_comm,dist_eq_norm, ← integral_sub hi (hf n)]
  have hb : ∀ᵐ x ∂volume.restrict S, ‖a x - f n x‖ ≤ ε/(m+1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [← dist_eq_norm]
    exact (hn x hx).le
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const hb) ?_
  exact (mul_lt_mul_of_pos_left (lt_add_one m) he).trans_eq
    (div_mul_cancel₀ ε (by positivity))

end Approx

end Matter
end

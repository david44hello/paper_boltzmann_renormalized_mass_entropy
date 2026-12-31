-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem trav_cancel (u : ℝ) (p : Phase) : trav u (trav (-u) p) = p := by
  obtain ⟨x, v⟩ := p
  simp [trav]

private theorem trav_joint_continuous :
    Continuous (fun z : ℝ × Phase => trav z.1 z.2) := by
  change Continuous (fun z : ℝ × Phase => ((z.2.1 + z.1 • z.2.2, z.2.2) : Phase))
  fun_prop

private theorem advect_joint_continuous {φ : State} (hc : Continuous φ) :
    Continuous (fun z : SpaceTime => advect φ z) := by
  have h1 : Continuous (fun z : SpaceTime => ((z.2.1 + (-z.1) • z.2.2, z.2.2) : Phase)) := by
    fun_prop
  exact hc.comp h1

private theorem trace_support (T : ℝ) {φ : State} (hs : HasCompactSupport φ) :
    ∃ K : Set Phase, IsCompact K ∧
      ∀ u ∈ Icc (0:ℝ) T, ∀ p : Phase, p ∉ K → advect φ (u, p) = 0 := by
  refine ⟨(fun z : ℝ × Phase => trav z.1 z.2) '' (Icc (0:ℝ) T ×ˢ tsupport φ),
    (isCompact_Icc.prod hs.isCompact).image trav_joint_continuous, ?_⟩
  intro u hu p hp
  by_contra hne
  have h1 : trav (-u) p ∈ Function.support φ := hne
  have h2 : trav (-u) p ∈ tsupport φ := subset_tsupport φ h1
  exact hp ⟨(u, trav (-u) p), ⟨hu, h2⟩, trav_cancel u p⟩

private theorem trace_bound (T : ℝ) {φ : State} (hc : Continuous φ)
    (hs : HasCompactSupport φ) :
    ∃ g : Phase → ℝ, Integrable g ∧
      ∀ u ∈ Icc (0:ℝ) T, ∀ (r : ℝ) (p : Phase),
        ‖Real.arctan r * advect φ (u, p)‖ ≤ g p := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨K, hK, hz⟩ := trace_support T hs
  haveI : IsFiniteMeasureOnCompacts (volume : Measure Phase) := by
    rw [show (volume : Measure Phase) = (volume : Measure V).prod (volume : Measure V)
      from Measure.volume_eq_prod V V]
    infer_instance
  refine ⟨K.indicator (fun _ => Real.pi / 2 * C), ?_, ?_⟩
  · rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne enorm_ne_top
  · intro u hu r p
    by_cases hp : p ∈ K
    · have ha : ‖Real.arctan r‖ ≤ Real.pi / 2 := by
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan r).le,
          (Real.arctan_lt_pi_div_two r).le⟩
      have hb : ‖advect φ (u, p)‖ ≤ C := hC _
      have hpi : (0:ℝ) ≤ Real.pi / 2 := (norm_nonneg _).trans ha
      rw [Set.indicator_of_mem hp, norm_mul]
      exact mul_le_mul ha hb (norm_nonneg _) hpi
    · rw [hz u hu p hp, Set.indicator_of_notMem hp]
      simp

private theorem trace_subseq {Ω : Region} {f : ℕ → State} {g : State}
    (hf : ∀ n, Integrable (f n) (phase Ω)) (hg : Integrable g (phase Ω))
    (h : Tendsto (fun n => ∫ p, |f n p - g p| ∂phase Ω) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ p ∂phase Ω, Tendsto (fun n => f (ns n) p) atTop (𝓝 (g p)) := by
  have he : Tendsto (fun n => eLpNorm (f n - g) 1 (phase Ω)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h1
    refine h1.congr fun n => ?_
    have hi : Integrable (f n - g) (phase Ω) := (hf n).sub hg
    have h2 : (∫ p, |f n p - g p| ∂phase Ω) = ∫ p, ‖(f n - g) p‖ ∂phase Ω := by
      simp only [Pi.sub_apply, Real.norm_eq_abs]
    calc ENNReal.ofReal (∫ p, |f n p - g p| ∂phase Ω)
        = ENNReal.ofReal (∫ p, ‖(f n - g) p‖ ∂phase Ω) := by rw [h2]
      _ = ∫⁻ p, ‖(f n - g) p‖ₑ ∂phase Ω := ofReal_integral_norm_eq_lintegral_enorm hi
      _ = eLpNorm (f n - g) 1 (phase Ω) :=
          (eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable).symm
  have hmeas : TendstoInMeasure (phase Ω) f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero he
  exact hmeas.exists_seq_tendsto_ae

theorem trace_continuous {T : ℝ} {F : Trajectory} {Ω : Region}
    (hi : ∀ t ∈ Icc 0 T, Integrable (F t) (phase Ω))
    (hm : ∀ t ∈ Icc 0 T, AEMeasurable (F t))
    (h : ∀ t ∈ Icc 0 T, Tendsto (fun s => ∫ p, |F s p - F t p| ∂phase Ω)
      (𝓝[Icc 0 T] t) (𝓝 0))
    (hl : ∀ (u : ℕ → ℝ) (t : ℝ), (∀ n, u n ∈ Icc 0 T) → t ∈ Icc 0 T →
      (∀ᵐ p ∂phase Ω, Tendsto (fun n => F (u n) p) atTop (𝓝 (F t p))) →
      ∀ᵐ p, Tendsto (fun n => F (u n) p) atTop (𝓝 (F t p)))
    {φ : State} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ p, Real.arctan (F t p) * advect φ (t,p)) (Icc 0 T) := by
  intro t ht
  change Tendsto (fun s : ℝ => ∫ p, Real.arctan (F s p) * advect φ (s,p))
    (𝓝[Icc 0 T] t) (𝓝 (∫ p, Real.arctan (F t p) * advect φ (t,p)))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hev : ∀ᶠ n in atTop, ns n ∈ Icc 0 T := hns.eventually eventually_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hu : ∀ n, ns (n + N) ∈ Icc 0 T := fun n => hN _ (Nat.le_add_left N n)
  have hlim : Tendsto (fun n => ns (n + N)) atTop (𝓝[Icc 0 T] t) :=
    hns.comp (tendsto_add_atTop_nat N)
  have hL1 : Tendsto (fun n => ∫ p, |F (ns (n + N)) p - F t p| ∂phase Ω) atTop (𝓝 0) :=
    (h t ht).comp hlim
  obtain ⟨ks, hks, hae⟩ := trace_subseq (Ω := Ω) (f := fun n => F (ns (n + N))) (g := F t)
    (fun n => hi _ (hu n)) (hi t ht) hL1
  have hall : ∀ᵐ p, Tendsto (fun n => F (ns (ks n + N)) p) atTop (𝓝 (F t p)) :=
    hl (fun n => ns (ks n + N)) t (fun n => hu (ks n)) ht hae
  have hcomp : Tendsto (fun n => ns (ks n + N)) atTop (𝓝 t) :=
    (hlim.comp hks.tendsto_atTop).mono_right nhdsWithin_le_nhds
  have hadv := advect_joint_continuous hc
  obtain ⟨g, hg, hb⟩ := trace_bound T hc hs
  refine ⟨fun n => ks n + N, ?_⟩
  change Tendsto (fun n : ℕ => ∫ p, Real.arctan (F (ns (ks n + N)) p) *
      advect φ (ns (ks n + N), p)) atTop
    (𝓝 (∫ p, Real.arctan (F t p) * advect φ (t,p)))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence g ?_ hg ?_ ?_
  · intro n
    have h1 : AEStronglyMeasurable (fun p : Phase => Real.arctan (F (ns (ks n + N)) p))
        volume :=
      (Real.measurable_arctan.comp_aemeasurable (hm _ (hu (ks n)))).aestronglyMeasurable
    have h2 : Continuous (fun p : Phase => advect φ (ns (ks n + N), p)) := by
      have h3 : Continuous (fun p : Phase => ((ns (ks n + N), p) : SpaceTime)) := by
        fun_prop
      exact hadv.comp h3
    exact h1.mul h2.aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun p => hb _ (hu (ks n)) _ p
  · filter_upwards [hall] with p hp
    have h1 : Tendsto (fun n => Real.arctan (F (ns (ks n + N)) p)) atTop
        (𝓝 (Real.arctan (F t p))) :=
      (Real.continuous_arctan.tendsto (F t p)).comp hp
    have h2 : Tendsto (fun n => ((ns (ks n + N), p) : SpaceTime)) atTop (𝓝 (t, p)) :=
      hcomp.prodMk_nhds tendsto_const_nhds
    have h3 : Tendsto (fun n => advect φ (ns (ks n + N), p)) atTop (𝓝 (advect φ (t, p))) :=
      (hadv.tendsto (t, p)).comp h2
    exact h1.mul h3
end Matter
end

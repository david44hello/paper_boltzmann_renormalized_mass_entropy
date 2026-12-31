-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.WindowLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem thin_shell {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (weak : WeakSource A g J μ) (χ : ℝ → Gas) (wins : ∀ r ∈ Ioc 0 1, Window (χ r) r)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (hc : ContinuousAt (atom μ) s)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ r b : ℝ, 0 < r ∧ s < b ∧ b ≤ t ∧
      ∀ x ∈ Icc s b, annulusMass (μ x) r ≤ ENNReal.ofReal δ := by
  have hlim := window_limit (μ s) (weak.finite s hs) χ wins
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ v, χ r v ∂μ s) < atom μ s + δ :=
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (atom μ s) hd))
  have hrad : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, hrδ⟩ := (hrad.and hsmall).exists
  have hw := wins r hr
  have hbound : ∃ C : ℝ, ∀ v, |χ r v| ≤ C := by
    refine ⟨1, fun v => ?_⟩
    rw [abs_of_nonneg (hw.range v).1]
    exact (hw.range v).2
  have hcont : ContinuousWithinAt
      (fun x => (∫ v, χ r v ∂μ x) - atom μ x) (Ici 0) s :=
    (weak.continuous (χ r) hw.regular.2.1.continuous hbound s hs).sub
      hc.continuousWithinAt
  have hdiff : (∫ v, χ r v ∂μ s) - atom μ s < δ := by
    linarith only [hrδ]
  have hnear : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] s,
      (∫ v, χ r v ∂μ x) - atom μ x < δ :=
    hcont.tendsto.eventually (gt_mem_nhds hdiff)
  have hset : {x : ℝ | x ∈ Ici (0 : ℝ) →
      (∫ v, χ r v ∂μ x) - atom μ x < δ} ∈ 𝓝 s :=
    eventually_nhdsWithin_iff.mp hnear
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hset
  obtain ⟨b, hsb, hb⟩ := exists_between (lt_min hst (lt_add_of_pos_right s hε))
  refine ⟨r, b, hr.1, hsb, (hb.trans_le (min_le_left _ _)).le, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := hs.trans hx.1
  have hxb : x ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hlt : x < s + ε := hx.2.trans_lt (hb.trans_le (min_le_right _ _))
    linarith only [hlt]
  have hxδ : (∫ v, χ r v ∂μ x) - atom μ x < δ :=
    hball hxb hx0
  unfold atom at hxδ
  have hmass : (μ x).real {v : V | v ≠ 0 ∧ ‖v‖ ≤ r} ≤ δ := by
    have hshell := shell_bound (μ x) (weak.finite x hx0) hr.1 hw
    linarith only [hshell, hxδ]
  have hfin : annulusMass (μ x) r ≠ ⊤ := by
    unfold annulusMass
    exact ne_top_of_le_ne_top (weak.finite x hx0) (measure_mono (subset_univ _))
  calc
    annulusMass (μ x) r = ENNReal.ofReal (annulusMass (μ x) r).toReal :=
      (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hmass

end Matter
end

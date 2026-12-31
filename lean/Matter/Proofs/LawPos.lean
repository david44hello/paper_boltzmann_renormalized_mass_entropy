-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.GeneralExchange
public import Matter.Proofs.PositivePost

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma lintegral_zero_of_ae_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : ∀ᵐ a ∂μ, f a = 0) :
    (∫⁻ a, f a ∂μ) = 0 := by
  have h : f =ᵐ[μ] (fun _ => (0 : ℝ≥0∞)) := hf
  rw [lintegral_congr_ae h]
  simp

theorem pair_law_positive {Ω : Region} {B : Kernel} {F : Trajectory} {s t : ℝ}
    {ν : Measure Quad} (hν : PairLaw Ω B F s t ν)
    (hp : ∀ᵐ u ∂volume.restrict (Icc s t), ∀ᵐ x ∂space Ω, ∀ᵐ v, 0 ≤ F u (x,v)) :
    ∀ᵐ p ∂ν, admissiblePair p := by
  let bad : Set Quad := {p : Quad | admissiblePair p}ᶜ
  have h₁ : MeasurableSet {p : Quad | 0 ≤ p.1.1} :=
    measurableSet_le measurable_const measurable_fst.fst
  have h₂ : MeasurableSet {p : Quad | 0 ≤ p.1.2} :=
    measurableSet_le measurable_const measurable_fst.snd
  have h₃ : MeasurableSet {p : Quad | 0 ≤ p.2.1} :=
    measurableSet_le measurable_const measurable_snd.fst
  have h₄ : MeasurableSet {p : Quad | 0 ≤ p.2.2} :=
    measurableSet_le measurable_const measurable_snd.snd
  have hbad : MeasurableSet bad :=
    (h₁.inter (h₂.inter (h₃.inter h₄))).compl
  have h := hν (bad.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hbad)
  rw [lintegral_indicator hbad, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  rw [ae_iff]
  change ν bad = 0
  rw [h]
  unfold totalObs
  apply lintegral_zero_of_ae_zero
  filter_upwards [hp] with u hu
  apply lintegral_zero_of_ae_zero
  filter_upwards [hu] with x hx
  have hpost := post_eventual (fun v => 0 ≤ slice (F u) x v) hx
  unfold observe
  apply lintegral_zero_of_ae_zero
  filter_upwards [hpost] with v hv
  apply lintegral_zero_of_ae_zero
  filter_upwards [hv] with w hw
  apply lintegral_zero_of_ae_zero
  filter_upwards [hw] with σ hσ
  have hnot : valuesAt (slice (F u) x) v w σ ∉ bad := by
    intro hmem
    exact hmem hσ
  rw [Set.indicator_of_notMem hnot, mul_zero]

end Matter
end

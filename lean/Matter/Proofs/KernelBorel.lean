-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem kernel_measurable {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α)
    {χ : Gas} (hc : RadialTest χ) :
    Measurable (fun p : V × V => kernelTest A χ p.1 p.2) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hd : MeasurableSet {p : V × V | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  let r : V × V → ℝ := fun p => if p.1 = p.2 then 1 else ‖p.1 - p.2‖
  have hr : Measurable r := by
    exact Measurable.ite hd measurable_const (measurable_fst.sub measurable_snd).norm
  have hp : ∀ p, r p ∈ Ioi (0 : ℝ) := by
    intro p
    change 0 < r p
    unfold r
    split
    · exact zero_lt_one
    · rename_i h
      exact norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsub : Measurable (fun p => (⟨r p, hp p⟩ : Ioi (0 : ℝ))) := by
    apply Measurable.subtype_mk
    exact hr
  have hA : Measurable (fun p => A (r p)) :=
    (continuousOn_iff_continuous_restrict.mp ha.continuous).measurable.comp hsub
  have hχ : Continuous χ := hc.2.1.continuous
  have hL : Continuous (fun q : (V × V) × Direction =>
      left q.1.1 q.1.2 q.2) := by
    unfold left
    fun_prop
  have hR : Continuous (fun q : (V × V) × Direction =>
      right q.1.1 q.1.2 q.2) := by
    unfold right
    fun_prop
  have hF : Continuous (fun q : (V × V) × Direction =>
      χ (left q.1.1 q.1.2 q.2) + χ (right q.1.1 q.1.2 q.2)) :=
    (hχ.comp hL).add (hχ.comp hR)
  have hI : StronglyMeasurable (fun p : V × V =>
      ∫ σ : Direction, χ (left p.1 p.2 σ) + χ (right p.1 p.2 σ) ∂angular) := by
    apply hF.stronglyMeasurable.integral_prod_right'
  have heq : (fun p : V × V => kernelTest A χ p.1 p.2) =
      (fun p : V × V => if p.1 = p.2 then 0 else A (r p) *
        ((∫ σ : Direction, χ (left p.1 p.2 σ) + χ (right p.1 p.2 σ) ∂angular)
          - χ p.1 - χ p.2)) := by
    funext p
    by_cases h : p.1 = p.2 <;> simp [kernelTest, r, h]
  rw [heq]
  exact Measurable.ite hd measurable_const
    (hA.mul ((hI.measurable.sub (hχ.measurable.comp measurable_fst)).sub
      (hχ.measurable.comp measurable_snd)))

theorem kernel_iterated_integrable {K : V → V → ℝ} {μ : Measure V}
    (hm : μ univ ≠ ⊤) (hk : Measurable (fun p : V × V => K p.1 p.2))
    (hb : ∃ B : ℝ, ∀ v w, |K v w| ≤ B) :
    Integrable (fun v => ∫ w, K v w ∂μ) μ ∧ ∀ v, Integrable (K v) μ := by
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hm⟩
  obtain ⟨B, hB⟩ := hb
  have hi : ∀ v, Integrable (K v) μ := by
    intro v
    have he : Continuous (fun w : V => (v, w)) := by fun_prop
    have hv : Measurable (K v) := hk.comp he.measurable
    refine (integrable_const B).mono' hv.aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    simpa only [Real.norm_eq_abs] using hB v w
  have ho : StronglyMeasurable (fun v => ∫ w, K v w ∂μ) := by
    apply hk.stronglyMeasurable.integral_prod_right'
  refine ⟨?_, hi⟩
  refine (integrable_const (∫ _ : V, B ∂μ)).mono' ho.aestronglyMeasurable ?_
  refine Eventually.of_forall fun v => ?_
  calc
    ‖∫ w, K v w ∂μ‖ ≤ ∫ w, ‖K v w‖ ∂μ :=
      norm_integral_le_integral_norm (K v)
    _ ≤ ∫ _ : V, B ∂μ := by
      apply integral_mono (hi v).norm (integrable_const B)
      intro w
      simpa only [Real.norm_eq_abs] using hB v w

end Matter
end

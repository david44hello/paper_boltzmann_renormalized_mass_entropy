-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private abbrev PairSample := ℝ × V × V × V × Direction

private theorem pair_lintegral_prod_step {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ≥0∞} {g : α → ℝ≥0∞}
    (hf : Measurable f)
    (h : ∀ x, Measurable (fun y => f (x, y)) →
      (∫⁻ y, f (x, y) ∂ν) = g x) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, g x ∂μ := by
  calc
    _ = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ := by
      apply lintegral_prod
      exact hf.aemeasurable
    _ = _ := by
      refine lintegral_congr_ae (Eventually.of_forall fun x => h x ?_)
      have hm : Measurable (fun y : β => (x, y)) :=
        measurable_const.prodMk measurable_id
      exact hf.comp hm

theorem pair_law_exists (Ω : Region) (B : Kernel) (F : Trajectory) (s t : ℝ)
    (hB : Measurable (fun z : (V × V) × Direction => B z.1.1 z.1.2 z.2))
    (hF : Measurable (Function.uncurry F)) :
    ∃ ν, PairLaw Ω B F s t ν := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  letI : SigmaFinite angular := by infer_instance
  letI : SigmaFinite (space Ω) := by
    cases Ω <;> simp only [space] <;> infer_instance
  letI : SigmaFinite ((volume : Measure V).prod angular) := by
    infer_instance
  letI : SigmaFinite ((volume : Measure V).prod ((volume : Measure V).prod angular)) := by
    infer_instance
  letI : SigmaFinite ((space Ω).prod
      ((volume : Measure V).prod ((volume : Measure V).prod angular))) := by
    infer_instance
  let μ : Measure PairSample :=
    (volume.restrict (Icc s t)).prod
      ((space Ω).prod ((volume : Measure V).prod ((volume : Measure V).prod angular)))
  let k : PairSample → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (B z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  let q : PairSample → Quad := fun z =>
    valuesAt (slice (F z.1) z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hk : Measurable k := by
    have hc : Continuous (fun z : PairSample =>
        ((z.2.2.1, z.2.2.2.1), z.2.2.2.2)) := by
      fun_prop
    exact (hB.comp hc.measurable).ennreal_ofReal
  have hq : Measurable q := by
    have heval (v : PairSample → V) (hv : Continuous v) :
        Measurable (fun z : PairSample => F z.1 (z.2.1, v z)) := by
      have hc : Continuous (fun z : PairSample => (z.1, z.2.1, v z)) := by
        fun_prop
      exact hF.comp hc.measurable
    have h₁ := heval (fun z => z.2.2.1) (by fun_prop)
    have h₂ := heval (fun z => z.2.2.2.1) (by fun_prop)
    have h₃ := heval (fun z => left z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by
      unfold left
      fun_prop)
    have h₄ := heval (fun z => right z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by
      unfold right
      fun_prop)
    exact (h₁.prodMk h₂).prodMk (h₃.prodMk h₄)
  refine ⟨Measure.map q (μ.withDensity k), ?_⟩
  intro h hh
  have hhq : Measurable (fun z => h (q z)) := hh.comp hq
  have hm : Measurable (fun z => k z * h (q z)) := hk.mul hhq
  calc
    (∫⁻ p, h p ∂Measure.map q (μ.withDensity k)) =
        ∫⁻ z, h (q z) ∂μ.withDensity k := by
      exact lintegral_map hh hq
    _ = ∫⁻ z, k z * h (q z) ∂μ := by
      apply lintegral_withDensity_eq_lintegral_mul <;>
        first | exact hk | exact hhq
    _ = totalObs Ω B F s t h := by
      unfold μ totalObs observe
      refine pair_lintegral_prod_step hm ?_
      intro u hu
      refine pair_lintegral_prod_step hu ?_
      intro x hx
      refine pair_lintegral_prod_step hx ?_
      intro v hv
      refine pair_lintegral_prod_step hv ?_
      intro w _
      rfl

end Matter
end

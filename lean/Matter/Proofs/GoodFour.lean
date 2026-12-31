-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere
public import Matter.Proofs.PairSwap

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

set_option maxHeartbeats 600000 in
theorem good_weight_borel (γ ε : ℝ) {b : ℝ → ℝ} {g : Gas}
    (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun p : (V × V) × Direction => goodWeight γ ε b g p.1.1 p.1.2 p.2) := by
  have hc : Continuous (fun p : (V × V) × Direction =>
      child ε p.1.1 p.1.2 p.2) := by
    unfold child
    fun_prop
  have hs : MeasurableSet {p : (V × V) × Direction | far ε p.1.1 p.1.2 p.2} := by
    unfold far child
    apply IsClosed.measurableSet
    apply isClosed_le <;> fun_prop
  have hgv : Measurable (fun p : (V × V) × Direction => g p.1.1) :=
    hg.comp (measurable_fst.comp measurable_fst)
  have hgc : Measurable (fun p : (V × V) × Direction =>
      g (child ε p.1.1 p.1.2 p.2)) :=
    hg.comp hc.measurable
  have hgrad := pairSwap_measurable_grad γ b hb
  change Measurable
    ({p : (V × V) × Direction | far ε p.1.1 p.1.2 p.2}.indicator
      (fun p => ENNReal.ofReal (grad γ b p.1.1 p.1.2 p.2) *
        ENNReal.ofReal (g p.1.1 * g (child ε p.1.1 p.1.2 p.2))))
  exact (hgrad.ennreal_ofReal.mul (hgv.mul hgc).ennreal_ofReal).indicator hs

private lemma good_four_prod (f : V → V → Direction → ℝ≥0∞)
    (hf : Measurable (fun p : (V × V) × Direction => f p.1.1 p.1.2 p.2)) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ, f v w σ ∂angular) =
      ∫⁻ p : (V × V) × Direction, f p.1.1 p.1.2 p.2
        ∂(((volume : Measure V).prod (volume : Measure V)).prod angular) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hm : Measurable (fun q : V × V => ∫⁻ σ, f q.1 q.2 σ ∂angular) := by
    exact hf.lintegral_prod_right'
  symm
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_prod _ hm.aemeasurable

private lemma good_four_add (f g : V → V → Direction → ℝ≥0∞)
    (hf : Measurable (fun p : (V × V) × Direction => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : (V × V) × Direction => g p.1.1 p.1.2 p.2)) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ, f v w σ + g v w σ ∂angular) =
      (∫⁻ v, ∫⁻ w, ∫⁻ σ, f v w σ ∂angular) +
      (∫⁻ v, ∫⁻ w, ∫⁻ σ, g v w σ ∂angular) := by
  rw [good_four_prod (fun v w σ => f v w σ + g v w σ) (hf.add hg),
    good_four_prod f hf, good_four_prod g hg]
  exact lintegral_add_left hf (fun p : (V × V) × Direction => g p.1.1 p.1.2 p.2)

private lemma good_four_measurable_swap (f : V → V → Direction → ℝ≥0∞)
    (hf : Measurable (fun p : (V × V) × Direction => f p.1.1 p.1.2 p.2)) :
    Measurable (fun p : (V × V) × Direction =>
      f p.1.2 p.1.1 (oppositeDir p.2)) := by
  have hs : Continuous (fun p : (V × V) × Direction =>
      ((p.1.2, p.1.1), oppositeDir p.2)) := by
    apply Continuous.prodMk
    · fun_prop
    · unfold oppositeDir
      apply Continuous.subtype_mk
      fun_prop
  exact hf.comp hs.measurable

set_option maxHeartbeats 600000 in
theorem four_integrals (f g : V → V → Direction → ℝ≥0∞)
    (hf : Measurable (fun p : (V × V) × Direction => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : (V × V) × Direction => g p.1.1 p.1.2 p.2)) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ, (f v w σ + f w v (oppositeDir σ)) +
      (g v w σ + g w v (oppositeDir σ)) ∂angular) =
    ((∫⁻ v, ∫⁻ w, ∫⁻ σ, f v w σ ∂angular) + (∫⁻ v, ∫⁻ w, ∫⁻ σ, g v w σ ∂angular)) * 2 := by
  have hfs := good_four_measurable_swap f hf
  have hgs := good_four_measurable_swap g hg
  rw [good_four_add
        (fun v w σ => f v w σ + f w v (oppositeDir σ))
        (fun v w σ => g v w σ + g w v (oppositeDir σ))
        (hf.add hfs) (hg.add hgs),
      good_four_add f (fun v w σ => f w v (oppositeDir σ)) hf hfs,
      good_four_add g (fun v w σ => g w v (oppositeDir σ)) hg hgs,
      pairSwap_lintegral f hf, pairSwap_lintegral g hg, mul_two]
  ac_rfl

end Matter
end

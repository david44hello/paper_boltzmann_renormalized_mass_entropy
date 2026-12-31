-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxTight
public import Matter.Proofs.ApproxFourier
public import Matter.Proofs.ApproxRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

open Complex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]

theorem char_cont (L : StrongDual ℝ X) :
    Continuous (fun μ : FiniteMeasure X => charFunDual (μ : Measure X) L) := by
  simp only [charFunDual_apply]
  apply FiniteMeasure.continuous_integral_of_continuous_of_norm_le 1
  · fun_prop
  · intro v; simp

theorem char_repr (μ : Measure V) [IsFiniteMeasure μ] (L : StrongDual ℝ V) :
    charFunDual μ L = ((∫ v, Real.cos (L v) ∂μ : ℝ) : ℂ) +
      ((∫ v, Real.sin (L v) ∂μ : ℝ) : ℂ) * I := by
  have hc : Integrable (fun v => (Real.cos (L v) : ℂ)) μ :=
    (int_bdd (show Measurable (fun v => Real.cos (L v)) by fun_prop)
      (fun _ => Real.abs_cos_le_one _)).ofReal
  have hs : Integrable (fun v => (Real.sin (L v) : ℂ)) μ :=
    (int_bdd (show Measurable (fun v => Real.sin (L v)) by fun_prop)
      (fun _ => Real.abs_sin_le_one _)).ofReal
  rw [charFunDual_apply,← integral_complex_ofReal,← integral_complex_ofReal,
      ← integral_mul_const,← integral_add hc (hs.mul_const I)]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by simp [Complex.exp_mul_I]

variable {ι : Type*} {l : Filter ι}

theorem by_chars [CompleteSpace X] {F : ι → FiniteMeasure X} {ν : FiniteMeasure X}
    {K : Set (FiniteMeasure X)} (hk : IsCompact K) (he : ∀ᶠ i in l, F i ∈ K)
    (ht : ∀ L : StrongDual ℝ X, Tendsto (fun i => charFunDual (F i : Measure X) L) l
      (𝓝 (charFunDual (ν : Measure X) L))) :
    Tendsto F l (𝓝 ν) := by
  refine hk.tendsto_nhds_of_unique_mapClusterPt he fun μ _ hμ => ?_
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_charFunDual
  funext L
  have hc := hμ.continuousAt_comp (char_cont L).continuousAt
  exact eq_of_nhds_neBot (hc.clusterPt.mono (ht L)).neBot

theorem by_probes {F : ι → FiniteMeasure V} {ν : FiniteMeasure V}
    {K : Set (FiniteMeasure V)} (hk : IsCompact K) (he : ∀ᶠ i in l, F i ∈ K)
    (ht : ∀ φ C, Probe φ C → Tendsto (fun i => ∫ v, φ v ∂(F i : Measure V)) l
      (𝓝 (∫ v, φ v ∂(ν : Measure V)))) :
    Tendsto F l (𝓝 ν) := by
  apply by_chars hk he
  intro L
  simp only [char_repr]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht _ _ (cos_probe L))).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht _ _ (sin_probe L))).mul_const I)

def pair (μ : FiniteMeasure V) := pack ((μ : Measure V).prod (μ : Measure V))

theorem pair_tends {F : ι → FiniteMeasure V} {ν : FiniteMeasure V}
    {K : Set (FiniteMeasure Phase)} (hk : IsCompact K) (he : ∀ᶠ i in l, pair (F i) ∈ K)
    (ht : Tendsto F l (𝓝 ν)) :
    Tendsto (fun i => pair (F i)) l (𝓝 (pair ν)) := by
  apply by_chars hk he
  intro L
  simp only [pair,coe_pack,charFunDual_prod]
  exact ((char_cont _).continuousAt.tendsto.comp ht).mul
    ((char_cont _).continuousAt.tendsto.comp ht)

end Approx

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem pair_law_transfer {Ω : Region} {B B' : Kernel} {F G : Trajectory} {s t : ℝ}
    (h : ∀ᵐ u ∂volume.restrict (Icc s t), ∀ᵐ x ∂space Ω,
      ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂angular, B v w σ = B' v w σ ∧
        valuesAt (slice (F u) x) v w σ = valuesAt (slice (G u) x) v w σ)
    {ν : Measure Quad} (hν : PairLaw Ω B' G s t ν) :
    PairLaw Ω B F s t ν := by
  intro f hf
  rw [hν f hf]
  unfold totalObs observe
  apply lintegral_congr_ae
  filter_upwards [h] with u hu
  apply lintegral_congr_ae
  filter_upwards [hu] with x hx
  apply lintegral_congr_ae
  filter_upwards [hx] with v hv
  apply lintegral_congr_ae
  filter_upwards [hv] with w hw
  apply lintegral_congr_ae
  filter_upwards [hw] with σ hσ
  simp only [hσ.1, hσ.2]

private theorem lintegral_div_four {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) / 4 = ∫⁻ x, f x / 4 ∂μ := by
  change (∫⁻ x, f x ∂μ) * (4 : ℝ≥0∞)⁻¹ =
    ∫⁻ x, f x * (4 : ℝ≥0∞)⁻¹ ∂μ
  symm
  apply lintegral_mul_const'
  norm_num [ENNReal.inv_eq_top]

theorem pair_total_diss {Ω : Region} {B : Kernel} {F : Trajectory} {s t : ℝ}
    {ν : Measure Quad} (hν : PairLaw Ω B F s t ν) (hd : Measurable symD) :
    (∫⁻ p, symD p ∂ν) / 4 = totalD Ω B F s t := by
  rw [hν symD hd]
  unfold totalObs totalD
  rw [lintegral_div_four]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  exact lintegral_div_four (space Ω) (fun x => observe B (slice (F u) x) symD)

end Matter
end

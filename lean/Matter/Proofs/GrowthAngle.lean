-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthWeight
public import Matter.Proofs.OscCap
public import Matter.Proofs.AngleBand
public import Matter.Proofs.MaxwellBal

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

variable {r : ℝ}

def children (r : ℝ) (w : V) (σ : Direction) : ℝ :=
  weight r (left w 0 σ) + weight r (right w 0 σ)

theorem children_int (hr : 0 < r) (w : V) : Integrable (children r w) angular := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hc : Continuous (children r w) := by
    have h := (weight_smooth r).continuous
    unfold children left right
    fun_prop
  apply (integrable_const (2*r ^ (-3:ℝ))).mono' hc.aestronglyMeasurable
  refine ae_of_all _ fun σ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ children r w σ from
    add_nonneg (weight_nn _ _) (weight_nn _ _))]
  unfold children
  linarith only [weight_max hr (left w 0 σ), weight_max hr (right w 0 σ)]

theorem right_sq {w : V} (hw : w ≠ 0) (σ : Direction) :
    ‖right w 0 σ‖^2 = ‖w‖^2 * (1 - project w σ) / 2 := by
  have hp := norm_pos_iff.mpr hw
  rw [right, add_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num :
      (0 : ℝ) < 2⁻¹), mul_pow, norm_sub_sq_real, scaled_radius hp, real_inner_smul_right,
      project]
  field_simp
  ring

theorem band_average {w : V} (hw : w ≠ 0) (hr : 0 < r)
    {a b c k : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b)
    (hc : ∀ σ, c ≤ children r w σ)
    (hk : ∀ σ, project w σ ∈ Icc a b → c + k ≤ children r w σ) :
    c + ((b-a)/2) * k ≤ ∫ σ, children r w σ ∂angular := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let S := project w ⁻¹' Icc a b
  have hm : Measurable (project w) := by unfold project; fun_prop
  have hS : MeasurableSet S := hm measurableSet_Icc
  have hs : angular.real S = (b-a)/2 := by
    have he : Measure.map (project w) angular =
        ENNReal.ofReal (1/2:ℝ) • (volume.restrict (Ioo (-1:ℝ) 1)) := angular_marginal _ hw
    unfold Measure.real S
    rw [← Measure.map_apply hm measurableSet_Icc, he, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Ioo ha hb),
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    ring
  have hi := (integrable_const (μ := angular) k).indicator hS
  have hle : (∫ σ, c + S.indicator (fun _ => k) σ ∂angular) ≤
      ∫ σ, children r w σ ∂angular := by
    apply integral_mono ((integrable_const _).add hi) (children_int hr _)
    intro σ
    simp only [Pi.add_apply]
    by_cases h : σ ∈ S
    · rw [indicator_of_mem h]; exact hk σ h
    · rw [indicator_of_notMem h, add_zero]; exact hc σ
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_indicator hS, setIntegral_const, hs, smul_eq_mul] at hle
  exact hle

end Growth

end Matter
end

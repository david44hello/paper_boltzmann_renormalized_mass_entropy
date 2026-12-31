-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ChangePower
public import Matter.Proofs.AngularMass
public import Matter.Proofs.InverseDensity

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem angle_integral {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    {b : ℝ → ℝ} (hb : Measurable b) :
    (∫⁻ t, angleWeight ε b t) ≤
    4 * (∫⁻ s in Ioo (-1:ℝ) 1, ENNReal.ofReal (b s)) := by
  obtain ⟨hm, hi, hl⟩ := half_change he
  let f := (Icc (-1:ℝ) 1).indicator (fun t => ENNReal.ofReal (b t))
  have hf : Measurable f := hb.ennreal_ofReal.indicator measurableSet_Icc
  have hc : Measurable (angleChange ε) := by unfold angleChange; fun_prop
  have hd := inverse_density volume hc hm hl f hf
  unfold angleWeight
  rw [lintegral_indicator hm]
  calc
    _ = ∫⁻ t in goodAngles ε, f (angleChange ε t) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with t ht
      exact (indicator_of_mem (hi ht) (fun t => ENNReal.ofReal (b t))).symm
    _ ≤ _ := by
      unfold f at hd
      rw [lintegral_indicator measurableSet_Icc,
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hd
      simpa using hd

theorem good_angle_average {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    {b : ℝ → ℝ} (hb : Measurable b) {x : V} (hx : x ≠ 0) :
    (∫⁻ σ, angleWeight ε b (project x σ) ∂angular) ≤ 4 * angleMass b := by
  have hm : Measurable (angleWeight ε b) :=
    (hb.comp (show Measurable (angleChange ε) by unfold angleChange; fun_prop)
      ).ennreal_ofReal.indicator (half_change he).1
  have hp : Measurable (project x) := by unfold project; fun_prop
  have hd := angular_marginal x hx
  change Measure.map (project x) angular = _ at hd
  rw [← lintegral_map hm hp, hd, lintegral_smul_measure, smul_eq_mul, angleMass,
      mul_left_comm (4:ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  exact (setLIntegral_le_lintegral _ _).trans (angle_integral he hb)

end Matter
end

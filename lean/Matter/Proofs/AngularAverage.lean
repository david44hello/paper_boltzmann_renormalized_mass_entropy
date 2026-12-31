-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma angular_factor :
    (Exchange.sphereArea univ)⁻¹ * ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (1/2 : ℝ) := by
  have h : ENNReal.ofReal (2 * Real.pi) =
      Exchange.sphereArea univ * ENNReal.ofReal (1/2 : ℝ) := by
    rw [Exchange.sphereArea_univ_eq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [h, ← mul_assoc, ENNReal.inv_mul_cancel Exchange.sphereArea_univ_ne_zero
    Exchange.sphereArea_univ_ne_top, one_mul]

private lemma angular_unit_marginal (u : V) (hu : ‖u‖ = 1) :
    Measure.map (fun σ : Direction => inner ℝ u σ.val) angular =
      ENNReal.ofReal (1/2 : ℝ) • (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  let f : Direction → ℝ := fun σ => inner ℝ u σ.val
  have hf : Measurable f := by
    apply Continuous.measurable
    unfold f
    fun_prop
  change Measure.map f ((Exchange.sphereArea univ)⁻¹ • Exchange.sphereArea) = _
  apply Measure.ext
  intro s hs
  let F : ℝ → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hs
  have hmass (μ : Measure ℝ) : (∫⁻ x, F x ∂μ) = μ s := by
    simp [F, lintegral_indicator hs]
  have hpush : (Measure.map f Exchange.sphereArea) s =
      ENNReal.ofReal (2 * Real.pi) * (volume.restrict (Ioo (-1 : ℝ) 1)) s := by
    rw [← hmass (Measure.map f Exchange.sphereArea),
      ← hmass (volume.restrict (Ioo (-1 : ℝ) 1)), lintegral_map hF hf]
    simpa only [hu, div_one] using Exchange.sphere_dot_uniform u hu0 F hF
  rw [Measure.map_apply hf hs] at hpush
  rw [Measure.map_apply hf hs]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hpush, ← mul_assoc, angular_factor]

theorem angular_marginal (v : V) (hv : v ≠ 0) :
    Measure.map (fun σ : Direction => inner ℝ v σ.val / ‖v‖) angular =
      ENNReal.ofReal (1/2:ℝ) • (volume.restrict (Ioo (-1:ℝ) 1)) := by
  let u : V := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have heq : (fun σ : Direction => inner ℝ v σ.val / ‖v‖) =
      (fun σ : Direction => inner ℝ u σ.val) := by
    funext σ
    simp [u, inner_smul_left, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact angular_unit_marginal u hu

theorem angular_bound (b : ℝ → ℝ) (hb : AngularCutoff b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : V, v ≠ 0 →
      (∫⁻ σ : Direction, ENNReal.ofReal (b (inner ℝ v σ.val / ‖v‖)) ∂angular) ≤
        ENNReal.ofReal A := by
  let μ : Measure ℝ :=
    ENNReal.ofReal (1/2 : ℝ) • (volume.restrict (Ioo (-1 : ℝ) 1))
  have hi : Integrable b (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hb.2.1.mono_set Ioo_subset_Icc_self
  have h : Integrable (fun x => |b x|) μ := by
    unfold μ
    exact hi.abs.smul_measure ENNReal.ofReal_ne_top
  have hn : ∀ᵐ x ∂μ, 0 ≤ |b x| :=
    Eventually.of_forall fun x => abs_nonneg _
  refine ⟨∫ x, |b x| ∂μ, integral_nonneg (fun x => abs_nonneg _), ?_⟩
  intro v hv
  let f : Direction → ℝ := fun σ => inner ℝ v σ.val / ‖v‖
  have hf : Measurable f := by
    apply Continuous.measurable
    unfold f
    fun_prop
  have hmap : Measure.map f angular = μ := angular_marginal v hv
  have hm : AEMeasurable (fun x => ENNReal.ofReal |b x|) (Measure.map f angular) := by
    rw [hmap]
    exact h.aemeasurable.ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal h hn, ← hmap,
    lintegral_map' hm hf.aemeasurable]
  apply lintegral_mono
  intro σ
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end Matter
end

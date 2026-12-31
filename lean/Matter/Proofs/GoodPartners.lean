-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GoodAngles
public import Matter.Proofs.ChildDistance
public import Matter.Proofs.ChildAngle
public import Matter.Proofs.GoodIntegrate
public import Matter.Proofs.GoodBorel

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem good_point_est (γ : ℝ) {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    (b : ℝ → ℝ) (g : Gas) (v w : V) (σ : Direction)
    (h : far ε v w σ) (hne : w ≠ v) :
    goodWeight γ ε b g v w σ ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * changedWeight γ ε b g v (child ε v w σ) σ := by
  obtain ⟨ha, hangle, hle, hd⟩ := child_angle he hne h
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hs := speed_compare γ hx hle hd
  unfold goodWeight
  rw [indicator_of_mem (show w ∈ {z | far ε v z σ} from h)]
  unfold changedWeight speedPower angleWeight
  rw [indicator_of_mem ha, ← hangle, norm_sub_rev v (child ε v w σ)]
  change ENNReal.ofReal (‖v-w‖ ^ γ * b (project (v-w) σ)) * _ ≤ _
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (mul_le_mul_left (mul_le_mul_left hs _) _).trans_eq (by ring)

private theorem child_continuous (ε : ℝ) (v : V) (σ : Direction) :
    Continuous (fun w => child ε v w σ) := by
  unfold child
  fun_prop

private theorem far_measurable (ε : ℝ) (v : V) (σ : Direction) :
    MeasurableSet {w | far ε v w σ} := by
  have h : Continuous (fun w : V => ‖v-w‖^2) := by fun_prop
  have h' : Continuous (fun w => 2 * ‖child ε v w σ - v‖^2) :=
    continuous_const.mul (((child_continuous ε v σ).sub continuous_const).norm.pow 2)
  exact measurableSet_le h.measurable h'.measurable

private theorem change_three {f : V → V} {S : Set V} (hf : Measurable f)
    (hS : MeasurableSet S) (hl : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 4*dist (f x) (f y))
    (H : V → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ x in S, H (f x)) ≤ (4:ℝ≥0∞)^(Module.finrank ℝ V) * ∫⁻ y, H y := by
  exact inverse_density (volume : Measure V) hf hS hl H hH

private theorem measurable_on_slice (f : V → Direction → ℝ≥0∞)
    (hf : Measurable (fun z : V × Direction => f z.1 z.2)) (σ : Direction) :
    Measurable (fun u => f u σ) :=
  hf.comp (measurable_id.prodMk (measurable_const (a := σ)))

private theorem good_fixed_direction (γ : ℝ) {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    {b : ℝ → ℝ} {g : Gas} (hb : Measurable b) (hg : Measurable g) (v : V)
    (σ : Direction) :
    (∫⁻ w, goodWeight γ ε b g v w σ) ≤
      ENNReal.ofReal ((2:ℝ)^|γ|) * 64 * ∫⁻ u, changedWeight γ ε b g v u σ := by
  have hf := (child_continuous ε v σ).measurable
  have hS := far_measurable ε v σ
  have hd := change_three hf hS (child_inverse he v σ) _ (measurable_on_slice
    (changedWeight γ ε b g v) (good_weight_measurable γ ε hb hg v).2 σ)
  refine density_estimate hf hS (fun u => changedWeight γ ε b g v u σ)
    (fun w => goodWeight γ ε b g v w σ) hd (ENNReal.ofReal ((2:ℝ)^|γ|))
    ENNReal.ofReal_ne_top v ?_
    (fun w hw hne => good_point_est γ he b g v w σ hw hne)
  intro w hw
  unfold goodWeight
  rw [indicator_of_notMem hw]

theorem good_partner (γ : ℝ) {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    {b : ℝ → ℝ} {g : Gas} (hb : Measurable b) (hg : Measurable g) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ, goodWeight γ ε b g v w σ ∂angular) ≤
    ENNReal.ofReal ((2:ℝ)^|γ|) * 64 * 4 *
      observe (grad γ b) g (fun p => ENNReal.ofReal (incoming p)) := by
  rw [observe_incoming γ b hb g, ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro v
  dsimp only
  obtain ⟨h₁,h₂⟩ := good_weight_measurable γ ε hb hg v
  refine (swap_estimate (goodWeight γ ε b g v) (changedWeight γ ε b g v)
    (by finiteness : ENNReal.ofReal ((2:ℝ)^|γ|) * 64 ≠ ⊤) h₁ h₂
      (good_fixed_direction γ he hb hg v)).trans ?_
  rw [mul_assoc _ (4:ℝ≥0∞)]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono_ae
  have hne : ∀ᵐ u : V, u ≠ v := by simp [ae_iff]
  filter_upwards [hne] with u hu
  unfold changedWeight
  rw [lintegral_const_mul' _ _ (by unfold speedPower; finiteness)]
  exact (mul_le_mul_right (good_angle_average he hb (sub_ne_zero.mpr hu)) _).trans_eq
    (by ring)

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LiftShift
public import Matter.Proofs.ScalarTransport
public import Matter.Proofs.BrickSets
public import Matter.Proofs.PeriodicQ
public import Matter.Proofs.AlongProduct

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem compact_flux {Ω : Region} {B : Kernel} {F : Trajectory} {T : ℝ}
    (sol : Solution Ω B (Icc 0 T) F) {β : ℝ → ℝ} (hb : Allowed β)
    {ρ : ℝ → ℝ} (hρ : testTime T ρ) :
    compactFlux T (fun z => renorm β F z * deriv ρ z.1 + response β F B z * ρ z.1)
      (fun z => renorm β F z * ρ z.1) := by
  intro φ hd hc
  obtain ⟨hp, hdiff⟩ := time_product_test hρ hd hc
  refine Eq.trans ?_ (sol.equation β hb _ hp)
  apply integral_congr_ae
  filter_upwards with z
  simp only [cutoffIntegrand,renorm,response,qRate,hdiff]
  ring

theorem periodic_renorm {d : ℕ} {T : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution (.box d) B (Icc 0 T) F) {β : ℝ → ℝ} (hb : Allowed β) :
    periodicOn T (renorm β F) ∧ periodicOn T (response β F B) := by
  have hm := sol.measurable.aemeasurable
  have h₁ : AEMeasurable (renorm β F) (volume.restrict (Icc 0 T ×ˢ univ)) :=
    hb.1.continuous.measurable.comp_aemeasurable hm
  have h₂ : AEMeasurable (response β F B) (volume.restrict (Icc 0 T ×ˢ univ)) :=
    ((hb.1.continuous_deriv le_rfl).measurable.comp_aemeasurable hm).mul
      (q_measurable_whole sol)
  have hf (k : Brick) (u : ℝ) (hu : u ∈ Icc 0 T) :=
    sol.periodicLift u hu (move k) (fun i _ => brick_move k i)
  constructor
  · apply periodic_slices h₁
    intro k u hu
    filter_upwards [hf k u hu] with p hp
    simp only [renorm,shift,hp]
  · apply periodic_slices h₂
    intro k u hu
    filter_upwards [hf k u hu,lifted_Q (B := B) (sol.periodicLift u hu) (move k) (brick_move k)]
      with p hp hq
    simp only [response,shift,qRate,hp,hq]

theorem zero_of_domains
    (whole : ∀ (T : ℝ) (H K : SpaceTime → ℝ), Integrable H (timePhase .whole 0 T) →
      Integrable K (timePhase .whole 0 T) → compactFlux T H K →
      (∫ z, H z ∂timePhase .whole 0 T) = 0)
    (box : ∀ (T : ℝ) (H K : SpaceTime → ℝ), Integrable H (timePhase (.box 3) 0 T) →
      Integrable K (timePhase (.box 3) 0 T) → periodicOn T H → periodicOn T K →
      compactFlux T H K → (∫ z, H z ∂timePhase (.box 3) 0 T) = 0) :
    BoundaryStep := by
  intro Ω B F T _ _ sol β hb _ hi hj ρ hρ
  let H : SpaceTime → ℝ := fun z => renorm β F z * deriv ρ z.1 + response β F B z * ρ z.1
  let K : SpaceTime → ℝ := fun z => renorm β F z * ρ z.1
  have hr := hρ.1.continuous_deriv (by simp [smoothOrder])
  have hH : Integrable H (timePhase Ω 0 T) :=
    (time_factor hi hr).add (time_factor hj hρ.1.continuous)
  have hK : Integrable K (timePhase Ω 0 T) := time_factor hi hρ.1.continuous
  cases Ω with
  | whole => exact whole T H K hH hK (compact_flux sol hb hρ)
  | box d =>
    obtain ⟨h₁,h₂⟩ := periodic_renorm sol hb
    refine box T H K hH hK ?_ ?_ (compact_flux sol hb hρ)
    · intro k
      filter_upwards [h₁ k,h₂ k] with z hz hw
      unfold H
      rw [hz,hw]
      rfl
    · intro k
      filter_upwards [h₁ k] with z hz
      unfold K
      rw [hz]
      rfl

end Matter
end

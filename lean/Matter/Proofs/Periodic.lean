-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.PeriodicD
public import Matter.Proofs.PositivePost
public import Matter.Proofs.DissZero
public import Matter.Proofs.RestrictAll
public import Matter.Proofs.SpatialMoments

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Periodicity forces detailed balance without needing an entropy bound.
In particular, the proof never subtracts two infinite entropies. -/
theorem periodic_balance (test : TestingStep) (lim : LimitStep)
    (Ω : Region) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory) (P : ℝ)
    (hΩ : valid Ω) (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) univ F)
    (en : EBound Ω F univ) (hp : 0 < P) (hr : Repeats F P)
    (hn : number Ω (grad γ b) F 0 P ≠ ⊤) (hm : DissMeasurable Ω (grad γ b) F P) :
    LocalBalance Ω (grad γ b) F P := by
  have sol' := restrict_univ sol P
  obtain ⟨E, hE⟩ := en
  have en' : EBound Ω F (Icc 0 P) := ⟨E, fun t _ => hE t (mem_univ _)⟩
  have hd := period_zero hp hr (test Ω γ b F P hΩ hb hp.le sol' en' hn)
    (lim Ω γ b F P hΩ hb hp.le sol' en' hn)
  apply detailed_of_zero hm hd
  refine Eventually.of_forall ?_
  intro t
  have hi := sol.integrable t (mem_univ _)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t (mem_univ _))
  filter_upwards [density_slices hi (sol.nonneg t (mem_univ _)) hfin] with x hx
  exact post_nonnegative _ hx.2.2

theorem theorem_1_9 (test : TestingStep) (lim : LimitStep)
    (meas : ∀ Ω γ b F P, valid Ω → AngularCutoff b → Solution Ω (grad γ b) univ F →
      EBound Ω F univ → 0 < P → Repeats F P → number Ω (grad γ b) F 0 P ≠ ⊤ →
      DissMeasurable Ω (grad γ b) F P) (rig : RigidityStep) : PeriodicTheorem := by
  intro Ω γ b F P hΩ hb sol en hp hr hn
  exact rig Ω γ b F P hΩ hb sol en hp hr hn
    (periodic_balance test lim Ω γ b F P hΩ hb sol en hp hr hn
      (meas Ω γ b F P hΩ hb sol en hp hr hn))

end Matter
end

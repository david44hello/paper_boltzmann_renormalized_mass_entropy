-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.BorelObs
public import Matter.Proofs.BorelTrajectory
public import Matter.Proofs.BorelAngular
public import Matter.Proofs.MeasTransport
public import Matter.Proofs.Periodic

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The entropy production integrands are measurable up to null sets,
even when the supplied density and angular factor are not Borel. -/
theorem diss_measurable {Ω : Region} {T γ : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) (Icc 0 T) F) :
    DissMeasurable Ω (grad γ b) F T := by
  obtain ⟨c, hc, hb'⟩ := borel_angle hb
  obtain ⟨G, hG, hF⟩ := borel_trajectory sol
  apply meas_transfer _ (borel_obs γ c G hc hG)
  filter_upwards [hF] with t ht
  filter_upwards [ht] with x hx
  filter_upwards [hx, hb'] with v hv h₁
  filter_upwards [hv, h₁] with w hw h₂
  filter_upwards [hw, h₂] with σ hσ h₃
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hσ
  simp only [obs, grad, h₃, a₁, a₂, a₃, a₄]

theorem periodic_of_rigidity (test : TestingStep) (lim : LimitStep)
    (rig : RigidityStep) : PeriodicTheorem :=
  theorem_1_9 test lim (fun _ _ _ _ P _ hb sol _ _ _ _ =>
    diss_measurable hb (restrict_univ sol P)) rig

end Matter
end

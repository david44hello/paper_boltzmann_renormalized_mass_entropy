-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.BalanceRate
public import Matter.Proofs.PeriodicQ
public import Matter.Proofs.LatticeCover
public import Matter.Proofs.LiftMeas

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem whole_volume (T : ℝ) :
    timePhase .whole 0 T = (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) := by
  change (volume.restrict (Icc 0 T)).prod (volume : Measure Phase) =
    ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem periodic_grid {d : ℕ} {g : State} (hp : lifted (.box d) g) : latticePeriodic g :=
  fun k => hp (grid k) (fun i _ => ⟨k i,rfl⟩)

theorem measurable_lift {Ω : Region} {g : State} (hp : lifted Ω g)
    (hi : Integrable g (phase Ω)) : AEMeasurable g := by
  cases Ω with
  | whole => exact hi.1.aemeasurable
  | box d => exact lift_measurable (periodic_grid hp) hi grid_cover

theorem lift_convergence {Ω : Region} {f : ℕ → State} {g : State}
    (hp : ∀ n, lifted Ω (f n)) (hp' : lifted Ω g)
    (ha : ∀ᵐ p ∂phase Ω, Tendsto (fun n => f n p) atTop (𝓝 (g p))) :
    ∀ᵐ p, Tendsto (fun n => f n p) atTop (𝓝 (g p)) := by
  classical
  cases Ω with
  | whole => exact ha
  | box d =>
    let err : State := fun p => if Tendsto (fun n => f n p) atTop (𝓝 (g p)) then 0 else 1
    have he : latticePeriodic err := by
      intro k
      filter_upwards [ae_all_iff.mpr (fun n => periodic_grid (hp n) k),
        periodic_grid hp' k] with p h h'
      simp only [err,h,h']
    have h0 : ∀ᵐ p ∂phase (.box 3), err p = 0 := ha.mono fun p h => if_pos h
    filter_upwards [eq_lift_of_cube he h0] with p h
    by_contra hn
    simp [err,hn] at h

private theorem lift_rate {Ω : Region} {B : Kernel} {g : State}
    (hp : lifted Ω g) (hz : ∀ᵐ p ∂phase Ω, Q B (slice g p.1) p.2 = 0) :
    ∀ᵐ p : Phase, Q B (slice g p.1) p.2 = 0 := by
  cases Ω with
  | whole => exact hz
  | box d =>
    have h : latticePeriodic (fun p => Q B (slice g p.1) p.2) :=
      fun k => lifted_Q hp (grid k) (fun i => ⟨k i,rfl⟩)
    exact eq_lift_of_cube h hz

private theorem lift_rate_time {Ω : Region} {T : ℝ} (G : SpaceTime → ℝ)
    (h : ∀ t ∈ Icc 0 T, (∀ᵐ p ∂phase Ω, G (t,p) = 0) →
      ∀ᵐ p : Phase, G (t,p) = 0)
    (hm : AEMeasurable G (volume.restrict (Icc 0 T ×ˢ univ)))
    (hz : ∀ᵐ z ∂timePhase Ω 0 T, G z = 0) :
    ∀ᵐ z ∂timePhase .whole 0 T, G z = 0 := by
  rw [← whole_volume] at hm
  let : SFinite (phase Ω) := by cases Ω <;> simp only [phase,space] <;> infer_instance
  refine nested_zero (μ := volume.restrict (Icc 0 T)) (ν := volume) hm ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hz,ae_restrict_mem measurableSet_Icc] with t ht ht'
  exact h t ht' ht

theorem free_rate {Ω : Region} {T : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) (hd : LocalBalance Ω B F T) :
    ∀ᵐ z ∂timePhase .whole 0 T, qRate B F z = 0 := by
  exact lift_rate_time (Ω := Ω) (T := T) (qRate B F)
    (fun t ht => by simp only [qRate]; exact lift_rate (B := B) (sol.periodicLift t ht))
    (q_measurable_whole sol) (detailed_q_rate sol hd)

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.FreeLift
public import Matter.Proofs.AtanFree
public import Matter.Proofs.AdvectSmooth
public import Matter.Proofs.Travel
public import Matter.Proofs.TraceContinuity
public import Matter.Proofs.AtanMass
public import Matter.Proofs.ScalarTransport

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem arctan_allowed : Allowed Real.arctan := by
  have hm := (mass_approx 0).1
  have he : massApprox 0 = Real.arctan := by ext x; simp [massApprox]
  rwa [he] at hm

theorem advected_constant {Ω : Region} {T : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) (hd : LocalBalance Ω B F T)
    {φ : State} (hc : ContDiff ℝ smoothOrder φ) (hs : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ p, Real.arctan (F t p) * advect φ (t,p)) =
      ∫ p, Real.arctan (F 0 p) * advect φ (0,p) := by
  let A : SpaceTime → ℝ := fun z => Real.arctan (F z.1 z.2) * advect φ z
  have hm := sol.measurable.aemeasurable
  rw [← whole_volume] at hm
  have hi : Integrable A (timePhase .whole 0 T) := advect_int hm hc.continuous hs
  have he : scalarEquation T (fun u => ∫ p, A (u,p)) (fun _ => 0) := by
    have heq : (fun _ : ℝ => (0:ℝ)) =
        fun u : ℝ => ∫ _p : Phase, (0:ℝ) ∂phase .whole := by simp
    rw [heq]
    apply scalar_of_global (Ω := .whole) (H := A) (K := fun _ => 0) hi (integrable_zero _ _ _)
    intro ρ hρ
    obtain ⟨hφ,ha⟩ := advect_test hρ hc hs
    have h := sol.equation _ arctan_allowed _ hφ
    rw [← whole_volume] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [free_rate sol hd] with z hz
    change Q B (slice (F z.1) z.2.1) z.2.2 = 0 at hz
    simp only [A,hz,ha]
    ring
  have hc' : ContinuousOn (fun u => ∫ p, A (u,p)) (Icc 0 T) :=
    trace_continuous sol.integrable
      (fun u hu => measurable_lift (sol.periodicLift u hu) (sol.integrable u hu))
      sol.continuous (fun u t hu ht => lift_convergence
        (fun n => sol.periodicLift (u n) (hu n)) (sol.periodicLift t ht)) hc.continuous hs
  have h := scalar_balance le_rfl ht.1 ht.2 hc' (integrableOn_zero) he
  rw [integral_zero] at h
  exact sub_eq_zero.mp h

theorem free_traces {Ω : Region} {T : ℝ} {B : Kernel} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) (hd : LocalBalance Ω B F T) :
    traces F T := by
  intro t ht
  have hm (u : ℝ) (hu : u ∈ Icc 0 T) :=
    measurable_lift (sol.periodicLift u hu) (sol.integrable u hu)
  have h₁ := bounded_slice ((hm t ht).comp_quasiMeasurePreserving
    (trav_preserve t).quasiMeasurePreserving)
  have h₂ := bounded_slice (hm 0 ⟨le_rfl,ht.1.trans ht.2⟩)
  have he : ∀ᵐ p : Phase, Real.arctan (F t (trav t p)) = Real.arctan (F 0 p) := by
    refine ae_eq_of_integral_contDiff_smul_eq h₁ h₂ ?_
    intro φ hc hs
    have h := advected_constant sol hd hc hs ht
    have h' := (trav_preserve t).integral_comp (trav_embedding t)
      (fun p => Real.arctan (F t p) * advect φ (t,p))
    rw [← h'] at h
    simpa only [advect,trav,neg_smul,neg_zero,zero_smul,add_zero,add_neg_cancel_right,
      Function.comp_apply,smul_eq_mul,Prod.mk.eta,mul_comm] using h
  filter_upwards [he] with p hp
  exact Real.arctan_injective hp

end Matter
end

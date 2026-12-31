-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.FullTest
public import Matter.Proofs.LocalQ
public import Matter.Proofs.MomentFluxInt
public import Matter.Proofs.StreamCutoff
public import Matter.Proofs.TileGradient
public import Matter.Proofs.TestStream
public import Matter.Proofs.StreamLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem gas_bounded {W : Gas} (hd : ContDiff ℝ smoothOrder W) (hc : HasCompactSupport W) :
    ∃ C : ℝ, ∀ x, |W x| ≤ C := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport W) from hc).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨max C 0,fun x => ?_⟩
  by_cases h : W x = 0
  · rw [h,abs_zero]
    exact le_max_right _ _
  exact (Real.norm_eq_abs _).symm.trans_le ((hC x (subset_closure h)).trans (le_max_left _ _))

theorem moment_equation {γ T : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution .whole (grad γ b) (Icc 0 T) F)
    (hn : number .whole (grad γ b) F 0 T ≠ ⊤)
    (hv : Integrable (fun z : SpaceTime => ‖z.2.2‖ * F z.1 z.2) (timePhase .whole 0 T)) :
    momentEquation F T := by
  intro W hd hc
  obtain ⟨C,hC⟩ := gas_bounded hd hc
  have hw : Measurable (fun z : SpaceTime => W z.2.1) :=
    hd.continuous.measurable.comp (measurable_fst.comp measurable_snd)
  have hf := density_integrable_time sol
  have hq := (q_rate_zero hb sol hn le_rfl le_rfl).1
  let H := fun z : SpaceTime => F z.1 z.2 * W z.2.1
  let K := fun z : SpaceTime => F z.1 z.2 * fderiv ℝ W z.2.1 z.2.2
  have hi : Integrable H (timePhase .whole 0 T) :=
    bounded_factor hf hw (C := C) (ae_of_all _ fun z => hC _)
  have hk : Integrable K (timePhase .whole 0 T) := (flux_bound hd hc hf.1 hv).1
  apply scalar_of_global hi hk
  intro ρ hρ
  let D := fun z : SpaceTime => H z * deriv ρ z.1 + K z * ρ z.1
  let P := fun z : SpaceTime => qRate (grad γ b) F z * ρ z.1 * W z.2.1
  have hD : Integrable D (timePhase .whole 0 T) :=
    (time_factor hi (hρ.1.continuous_deriv (by simp [smoothOrder]))).add
      (time_factor hk hρ.1.continuous)
  have hP : Integrable P (timePhase .whole 0 T) :=
    bounded_factor (time_factor hq hρ.1.continuous) hw (C := C) (ae_of_all _ fun z => hC _)
  suffices heq : (∫ z, D z + P z ∂timePhase .whole 0 T) = 0 by
    rw [integral_add hD hP, weighted_q_zero hb sol hn W ρ hP, add_zero] at heq
    exact heq
  obtain ⟨w,_,_,hw',hl⟩ := compact_cutoffs
  refine stream_limit (H := fun z => D z + P z) (K := P)
    (φ := fun n p => w n p.2) (ψ := fun _ _ => 0) (C := 0)
    (hD.add hP) hP (fun n => ⟨(hw' n).1.continuous.measurable.comp measurable_snd,
      measurable_const⟩) (fun n p => ⟨(hw' n).2.2.1 _,by simp⟩) ?_ ?_
  · intro p
    filter_upwards [hl p.2] with n hn
    exact ⟨hn.1,rfl⟩
  · intro n
    obtain ⟨h₁,h₂,_⟩ := separable_smooth hd (hw' n).1 hc (hw' n).2.1
    refine Eq.trans ?_ (full_test sol hq ρ hρ _ h₁ h₂)
    apply integral_congr_ae
    filter_upwards with z
    simp only [D,P,H,K,separated_stream hd (hw' n).1]
    unfold separableTest
    ring

end Matter
end

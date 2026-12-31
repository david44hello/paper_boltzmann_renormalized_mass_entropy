-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.MomentEquation
public import Matter.Proofs.PositionDerivative
public import Matter.Proofs.PositionEnergy
public import Matter.Proofs.PositionFatou
public import Matter.Proofs.PositionGradient
public import Matter.Proofs.MomentSlice
public import Matter.Proofs.TimeGronwall
public import Matter.Proofs.WeightedTime
public import Matter.Proofs.MassTest
public import Matter.Proofs.Domains

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem scalar_estimate {T B D : ℝ} {y R : ℝ → ℝ}
    (hd : 0 ≤ D) (hy : ContinuousOn y (Icc 0 T)) (hr : IntegrableOn R (Icc 0 T))
    (h₀ : y 0 ≤ B) (h : scalarEquation T y R)
    (hb : ∀ u ∈ Icc 0 T, R u ≤ y u + D) :
    ∀ u ∈ Icc 0 T, y u ≤ B + T*D + ∫ x in Icc 0 u, y x := by
  intro u hu
  have hsub : Icc (0:ℝ) u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
  have hi : IntegrableOn y (Icc 0 u) := (hy.mono hsub).integrableOn_Icc
  have hc : IntegrableOn (fun _ => D) (Icc (0:ℝ) u) := continuousOn_const.integrableOn_Icc
  have he := scalar_balance le_rfl hu.1 hu.2 hy hr h
  have hle : (∫ x in Icc 0 u, R x) ≤ ∫ x in Icc 0 u, y x + D := by
    refine integral_mono_ae (hr.mono_set hsub) (hi.add hc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hb _ (hsub hx)
  rw [integral_add hi hc,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal hu.1] at hle
  linarith only [he,hle,h₀,mul_le_mul_of_nonneg_right hu.2 hd]

theorem whole_position {γ T : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (ht : 0 ≤ T)
    (sol : Solution .whole (grad γ b) (Icc 0 T) F) (en : EBound .whole F (Icc 0 T))
    (hn : number .whole (grad γ b) F 0 T ≠ ⊤) (hpos : PositionMoment .whole (F 0)) :
    ∀ u ∈ Icc 0 T, PositionMoment .whole (F u) := by
  obtain ⟨E,hE⟩ := en
  have hft := density_integrable_time sol
  obtain ⟨hv,henergy⟩ := energy_time sol hE hft
  have he := moment_equation hb sol hn hv
  obtain ⟨w,C,hC,hw,hl⟩ := compact_cutoffs
  let A : ℝ := ∫ p : Phase, ‖p.1‖^2 * F 0 p
  let D := (1+2*C)^2 * max E 0
  have ha : 0 ≤ A := by
    apply integral_nonneg_of_ae
    filter_upwards [sol.nonneg 0 ⟨le_rfl,ht⟩] with p hp
    exact mul_nonneg (sq_nonneg _) hp
  have hd : 0 ≤ D := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  obtain ⟨M,hM⟩ := moment_gronwall ht (show 0 ≤ A + T*D from by positivity)
  have hw' (n : ℕ) := position_deriv (hw n).1 (hw n).2.1
  have hbound (n : ℕ) : ∀ u ∈ Icc 0 T, weightedMoment F (posWeight (w n)) u ≤ M := by
    obtain ⟨hs,hc,hder⟩ := hw' n
    obtain ⟨hy,hi⟩ := weighted_continuity sol hs hc
    have hfi := (flux_bound hs hc hft.1 hv).2
    have h₀ : weightedMoment F (posWeight (w n)) 0 ≤ A := by
      refine integral_mono_ae (hi 0 ⟨le_rfl,ht⟩) (hpos rfl) ?_
      filter_upwards [sol.nonneg 0 ⟨le_rfl,ht⟩] with p hp
      have hsq : w n p.1 ^ 2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using
          pow_le_pow_left₀ (abs_nonneg _) ((hw n).2.2.1 p.1) 2
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg ‖p.1‖) hsq) hp).trans_eq (mul_comm _ _)
    refine hM _ hy ?_ (scalar_estimate hd hy hfi h₀ (he _ hs hc) ?_)
    · intro u hu
      apply integral_nonneg_of_ae
      filter_upwards [sol.nonneg u hu] with p hp
      exact mul_nonneg hp (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · intro u hu
      have hi' := integral_energy (sol.integrable u hu) (sol.nonneg u hu)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE u hu))
      obtain ⟨_,_,hw1,hz,hf⟩ := hw n
      exact slice_bound hs hc (position_gradient (by positivity) hC.le hf hw1 hz hder)
        (sq_nonneg _) (sol.integrable u hu) (sol.nonneg u hu) (hi u hu) hi'.1 hi'.2
        (henergy u hu)
  intro u hu _
  refine moment_fatou (sol.integrable u hu) (sol.nonneg u hu) w
    (fun n => (hw n).1.continuous) ?_ (fun x => (hl x).mono fun _ hx => hx.1) M
    (fun n => hbound n u hu)
  exact fun n => gas_bounded (hw' n).1 (hw' n).2.1

theorem collision_moments : MomentStep := by
  intro Ω γ b F T hΩ hb ht sol en hn hpos
  have h := scalar_transport Ω _ F T hΩ ht sol en (q_rate_zero hb sol hn le_rfl le_rfl).1
  refine ⟨spatial_mass_constant hb sol hn h, ?_⟩
  cases Ω with
  | box d => exact fun _ _ heq => by cases heq
  | whole => exact whole_position hb ht sol en hn hpos

theorem collision_testing : TestingStep := cut_of_transport scalar_transport

end Matter
end

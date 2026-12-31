-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport
public import Matter.Proofs.MassBound
public import Matter.Proofs.RateMeas
public import Matter.Proofs.SpatialMoments

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem allowed_bounds {β : ℝ → ℝ} (h : Allowed β) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ≥ 0, |deriv β x| ≤ C) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |β x - β y| ≤ C * |x-y| := by
  obtain ⟨C,hC⟩ := h.2
  have hd (x : ℝ) (hx : 0 ≤ x) : |deriv β x| ≤ C :=
    (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right hx)).trans (hC x hx)
  refine ⟨C, (abs_nonneg _).trans (hd 0 le_rfl), hd, ?_⟩
  intro x y hx hy
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => h.1.differentiable one_ne_zero r)
      (fun r hr => (Real.norm_eq_abs _).trans_le (hd r hr)) hy hx

theorem beta_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hi : Integrable g μ) (hp : ∀ᵐ x ∂μ, 0 ≤ g x)
    {β : ℝ → ℝ} (h : Allowed β) (hz : β 0 = 0) :
    Integrable (fun x => β (g x)) μ := by
  obtain ⟨C,_,_,hb⟩ := allowed_bounds h
  refine (hi.abs.const_mul C).mono' (h.1.continuous.comp_aestronglyMeasurable hi.1) ?_
  filter_upwards [hp] with x hx
  simpa only [hz, sub_zero, Real.norm_eq_abs] using hb (g x) 0 hx le_rfl

theorem renorm_continuous {Ω : Region} {B : Kernel} {T : ℝ} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) {β : ℝ → ℝ} (h : Allowed β) (hz : β 0 = 0) :
    ContinuousOn (fun u => ∫ p, β (F u p) ∂phase Ω) (Icc 0 T) := by
  have hp (u : ℝ) (hu : u ∈ Icc 0 T) := nonnegative_on_phase (Ω := Ω) (sol.nonneg u hu)
  refine continuousOn_integral_of_l1 (F := fun u p => β (F u p))
    (fun u hu => beta_integrable (sol.integrable u hu) (hp u hu) h hz) ?_
  intro t ht
  obtain ⟨C,_,_,hb⟩ := allowed_bounds h
  have hlim := (sol.continuous t ht).const_mul C
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun _ => abs_nonneg _) _ hlim
  filter_upwards [self_mem_nhdsWithin] with u hu
  change (∫ p, |β (F u p) - β (F t p)| ∂phase Ω) ≤ C * ∫ p, |F u p - F t p| ∂phase Ω
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((sol.integrable u hu).sub (sol.integrable t ht)).abs.const_mul C) ?_
  filter_upwards [hp u hu, hp t ht] with p hu' ht'
  exact hb _ _ hu' ht'

theorem density_integrable_time {Ω : Region} {B : Kernel} {T : ℝ} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F) :
    Integrable (Function.uncurry F) (timePhase Ω 0 T) := by
  letI : SFinite (phase Ω) := by cases Ω <;> simp only [phase, space] <;> infer_instance
  have hm := (rate_measurable sol le_rfl le_rfl).1
  have hp := (density_nonneg_ae sol).filter_mono (ae_mono (timePhase_le (Ω := Ω) le_rfl le_rfl))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hp]
  obtain ⟨M,_,hM⟩ := sol.bounded_mass
  change (∫⁻ z, ENNReal.ofReal (Function.uncurry F z) ∂
    (volume.restrict (Icc 0 T)).prod (phase Ω)) < ⊤
  rw [lintegral_prod _ hm.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ _u in Icc 0 T, ENNReal.ofReal M := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hreal := ofReal_integral_eq_lintegral_ofReal (sol.integrable u hu)
        (nonnegative_on_phase (Ω := Ω) (sol.nonneg u hu))
      exact hreal.symm.trans_le (ENNReal.ofReal_le_ofReal (hM u hu))
    _ < ⊤ := by rw [setLIntegral_const, Real.volume_Icc]; finiteness

theorem beta_pair_integrable {Ω : Region} {B : Kernel} {T : ℝ} {F : Trajectory}
    (sol : Solution Ω B (Icc 0 T) F)
    (hi : Integrable (qRate B F) (timePhase Ω 0 T)) {β : ℝ → ℝ}
    (h : Allowed β) (hz : β 0 = 0) :
    Integrable (renorm β F) (timePhase Ω 0 T) ∧
    Integrable (response β F B) (timePhase Ω 0 T) := by
  have hp := (density_nonneg_ae sol).filter_mono (ae_mono (timePhase_le (Ω := Ω) le_rfl le_rfl))
  refine ⟨beta_integrable (density_integrable_time sol) hp h hz, ?_⟩
  obtain ⟨C,_,hd,_⟩ := allowed_bounds h
  have hm := (h.1.continuous_deriv le_rfl).comp_aestronglyMeasurable (density_integrable_time sol).1
  refine (hi.abs.const_mul C).mono' (hm.mul hi.1) ?_
  filter_upwards [hp] with z hz'
  change ‖deriv β (F z.1 z.2) * qRate B F z‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hd _ hz') (abs_nonneg _)

end Matter
end

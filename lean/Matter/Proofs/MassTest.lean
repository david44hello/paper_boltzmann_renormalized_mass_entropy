-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RateZero
public import Matter.Proofs.AtanMass
public import Matter.Proofs.EntropyLift
public import Matter.EntropyInputs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem mass_limit {Ω : Region} {g : State} (hi : Integrable g (phase Ω)) :
    Tendsto (fun n => ∫ p, massApprox n (g p) ∂phase Ω) atTop (𝓝 (totalMass Ω g)) := by
  refine tendsto_integral_of_dominated_convergence (fun p => |g p|) ?_ hi.abs ?_ ?_
  · intro n
    exact (mass_approx n).1.1.continuous.comp_aestronglyMeasurable hi.1
  · intro n
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact (mass_approx n).2.2.1 _
  exact ae_of_all _ fun p => (mass_approx_limit (g p)).1

private theorem rate_limit {Ω : Region} {γ T s t : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (sol : Solution Ω (grad γ b) (Icc 0 T) F)
    (hs : 0 ≤ s) (ht : t ≤ T)
    (hi : Integrable (qRate (grad γ b) F) (timePhase Ω s t)) :
    Tendsto (fun n => ∫ z, deriv (massApprox n) (F z.1 z.2) *
      qRate (grad γ b) F z ∂timePhase Ω s t) atTop
        (𝓝 (∫ z, qRate (grad γ b) F z ∂timePhase Ω s t)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => |qRate (grad γ b) F z|)
    ?_ hi.abs ?_ ?_
  · intro n
    have hcont : Continuous (deriv (massApprox n)) :=
      (mass_approx n).1.1.continuous_deriv le_rfl
    exact (hcont.comp_aestronglyMeasurable
      (rate_measurable sol hs ht).1.aestronglyMeasurable).mul hi.1
  · intro n
    filter_upwards with z
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mass_approx n).2.2.2 _)
  · filter_upwards with z
    simpa using ((mass_approx_limit (F z.1 z.2)).2.mul_const (qRate (grad γ b) F z))

theorem spatial_mass_constant {Ω : Region} {γ T : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) (Icc 0 T) F)
    (hn : number Ω (grad γ b) F 0 T ≠ ⊤)
    (h : ScalarBalance Ω (grad γ b) F T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    totalMass Ω (F t) = totalMass Ω (F 0) := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨hi, hz⟩ := q_rate_zero hb sol hn le_rfl ht.2
  have lim := rate_limit sol le_rfl ht.2 hi
  rw [hz] at lim
  have he := (mass_limit (sol.integrable t ht)).sub (mass_limit (sol.integrable 0 h₀))
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (he.congr' ?_) lim
  exact Eventually.of_forall fun n =>
    h _ (mass_approx n).1 (mass_approx n).2.1 0 t le_rfl ht.1 ht.2

private theorem etaTest_integral {Ω : Region} {g : State} (hi : Integrable g (phase Ω))
    (hp : ∀ᵐ p, 0 ≤ g p) (n : ℕ) :
    (∫ p, etaTest n (g p) ∂phase Ω) = cutH Ω n g - (1+n:ℝ) * totalMass Ω g := by
  unfold etaTest cutH totalMass
  rw [integral_sub (cut_integrable hi hp n) (hi.const_mul _), integral_const_mul]

theorem cut_of_transport (transport : TransportStep) : TestingStep := by
  intro Ω γ b F T hΩ hb ht sol en hn s t hs hst ht' n
  have h := transport Ω _ F T hΩ ht sol en (q_rate_zero hb sol hn le_rfl le_rfl).1
  have h₁ : s ∈ Icc 0 T := ⟨hs,hst.trans ht'⟩
  have h₂ : t ∈ Icc 0 T := ⟨hs.trans hst, ht'⟩
  obtain ⟨ha,hz,hd⟩ := eta_cutoff n
  have hcut := h _ ha hz s t hs hst ht'
  rw [etaTest_integral (sol.integrable _ h₂) (sol.nonneg _ h₂),
    etaTest_integral (sol.integrable _ h₁) (sol.nonneg _ h₁),
    spatial_mass_constant hb sol hn h t h₂,
    spatial_mass_constant hb sol hn h s h₁] at hcut
  have hderiv : ∀ z, deriv (etaTest n) z = cutLog n z - n := hd
  simp_rw [hderiv] at hcut
  rw [q_rate_test hb sol hn hs ht' n] at hcut
  linarith only [hcut]

end Matter
end

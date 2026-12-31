-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- A fixed smooth cutoff, equal to one on the unit ball and zero outside the ball
of radius two, with bounded derivative. -/
private theorem base_cutoff :
    ∃ (b : V → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ smoothOrder b ∧ HasCompactSupport b ∧
      (∀ x, |b x| ≤ 1) ∧ (∀ x, 2 ≤ ‖x‖ → b x = 0) ∧ (∀ x, ‖fderiv ℝ b x‖ ≤ C) ∧
      ∀ x, ‖x‖ < 1 → b =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  obtain ⟨b, hin, hout⟩ : ∃ b : ContDiffBump (0 : V), b.rIn = 1 ∧ b.rOut = 2 :=
    ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl, rfl⟩
  have hs : ContDiff ℝ smoothOrder (b : V → ℝ) := b.contDiff (n := (⊤ : ℕ∞))
  have hc : HasCompactSupport (b : V → ℝ) := b.hasCompactSupport
  have hcont : Continuous (fderiv ℝ (b : V → ℝ)) := hs.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hcont
  refine ⟨(b : V → ℝ), |C| + 1, by positivity, hs, hc, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (b.nonneg' x)]
    exact b.le_one
  · intro x hx
    apply b.zero_of_le_dist
    rw [hout, dist_zero_right]
    exact hx
  · intro x
    linarith [hC x, le_abs_self C]
  · intro x hx
    apply b.eventuallyEq_one_of_mem_ball
    rw [hin, Metric.mem_ball, dist_zero_right]
    exact hx

theorem compact_cutoffs :
    ∃ (w : ℕ → Gas) (C : ℝ), 0 < C ∧
      (∀ n, ContDiff ℝ smoothOrder (w n) ∧ HasCompactSupport (w n) ∧
        (∀ x, |w n x| ≤ 1) ∧ (∀ x, (n:ℝ)+1 ≤ ‖x‖/2 → w n x = 0) ∧
        (∀ x, ‖fderiv ℝ (w n) x‖ ≤ C / ((n:ℝ)+1))) ∧
      ∀ x, ∀ᶠ n in atTop, w n x = 1 ∧ fderiv ℝ (w n) x = 0 := by
  obtain ⟨b, C, hC, hs, hc, hb, hz, hd, h1⟩ := base_cutoff
  have hp : ∀ n : ℕ, (0:ℝ) < (n:ℝ) + 1 := fun n => by positivity
  have hnorm : ∀ (n : ℕ) (x : V), ‖((n:ℝ)+1)⁻¹ • x‖ = ‖x‖ / ((n:ℝ)+1) := by
    intro n x
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp n).le), div_eq_inv_mul]
  have hf : ∀ (n : ℕ) (x : V),
      fderiv ℝ (fun y : V => b (((n:ℝ)+1)⁻¹ • y)) x =
        ((n:ℝ)+1)⁻¹ • fderiv ℝ b (((n:ℝ)+1)⁻¹ • x) :=
    fun n x => fderiv_comp_smul _
  refine ⟨fun n x => b (((n:ℝ)+1)⁻¹ • x), C, hC,
    fun n => ⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ?_⟩
  · exact hs.comp (contDiff_const_smul (((n:ℝ)+1)⁻¹))
  · exact hc.comp_smul (inv_ne_zero (hp n).ne')
  · exact fun x => hb _
  · intro x hx
    have h2 : 2 ≤ ‖((n:ℝ)+1)⁻¹ • x‖ := by
      rw [hnorm, le_div_iff₀ (hp n)]
      linarith
    exact hz _ h2
  · intro x
    change ‖fderiv ℝ (fun y : V => b (((n:ℝ)+1)⁻¹ • y)) x‖ ≤ C / ((n:ℝ)+1)
    rw [hf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp n).le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hd _) (inv_nonneg.mpr (hp n).le)
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : ‖((n:ℝ)+1)⁻¹ • x‖ < 1 := by
      have hNn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      rw [hnorm, div_lt_one (hp n)]
      linarith
    have he := h1 _ hlt
    have h0 : fderiv ℝ b (((n:ℝ)+1)⁻¹ • x) = 0 :=
      he.fderiv_eq.trans (fderiv_const_apply 1)
    refine ⟨he.eq_of_nhds, ?_⟩
    change fderiv ℝ (fun y : V => b (((n:ℝ)+1)⁻¹ • y)) x = 0
    rw [hf, h0, smul_zero]
end Matter
end

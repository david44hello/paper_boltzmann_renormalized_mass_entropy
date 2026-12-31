-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem flux_bound {F : Trajectory} {T : ℝ} {W : Gas} (hd : ContDiff ℝ smoothOrder W)
    (hc : HasCompactSupport W) (hm : AEStronglyMeasurable (Function.uncurry F)
      (timePhase .whole 0 T))
    (hi : Integrable (fun z : SpaceTime => ‖z.2.2‖ * F z.1 z.2) (timePhase .whole 0 T)) :
    Integrable (fun z : SpaceTime => F z.1 z.2 * fderiv ℝ W z.2.1 z.2.2)
      (timePhase .whole 0 T) ∧ IntegrableOn (momentFlux F W) (Icc 0 T) := by
  have hd1 : ContDiff ℝ 1 W := hd.of_le (by
    change (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcont : Continuous (fderiv ℝ W) :=
    hd1.continuous_fderiv (by
      first
      | exact le_rfl
      | (rw [← WithTop.coe_one, ← WithTop.coe_zero]; simp)
      | (norm_cast; simp)
      | simp)
  have hcomp : IsCompact (tsupport W) := hc
  rcases (hcomp.image hcont.norm).bddAbove with ⟨C₀, hC₀⟩
  set C := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : V, ‖fderiv ℝ W x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport W
    · exact (hC₀ (mem_image_of_mem (fun x => ‖fderiv ℝ W x‖) hx)).trans (le_max_left C₀ 0)
    · have h0 : W =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hx] with y hy
        by_contra hy0
        exact hy (subset_tsupport W hy0)
      rw [h0.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv, norm_zero]
      exact hC_nonneg
  have hcont_apply : Continuous (fun z : SpaceTime => fderiv ℝ W z.2.1 z.2.2) :=
    (hcont.comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)
  have hm_prod : AEStronglyMeasurable
      (fun z : SpaceTime => F z.1 z.2 * fderiv ℝ W z.2.1 z.2.2) (timePhase .whole 0 T) :=
    hm.mul hcont_apply.aestronglyMeasurable
  have hle : ∀ z : SpaceTime,
      ‖F z.1 z.2 * fderiv ℝ W z.2.1 z.2.2‖ ≤ C * ‖‖z.2.2‖ * F z.1 z.2‖ := by
    intro z
    calc ‖F z.1 z.2 * fderiv ℝ W z.2.1 z.2.2‖
        = ‖F z.1 z.2‖ * ‖fderiv ℝ W z.2.1 z.2.2‖ := norm_mul _ _
      _ ≤ ‖F z.1 z.2‖ * (‖fderiv ℝ W z.2.1‖ * ‖z.2.2‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ W z.2.1).le_opNorm z.2.2) (norm_nonneg _)
      _ ≤ ‖F z.1 z.2‖ * (C * ‖z.2.2‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hC z.2.1) (norm_nonneg _)) (norm_nonneg _)
      _ = C * (‖‖z.2.2‖‖ * ‖F z.1 z.2‖) := by rw [norm_norm]; ring
      _ = C * ‖‖z.2.2‖ * F z.1 z.2‖ := by rw [norm_mul]
  have h1 : Integrable (fun z : SpaceTime => F z.1 z.2 * fderiv ℝ W z.2.1 z.2.2)
      (timePhase .whole 0 T) :=
    (hi.norm.const_mul C).mono' hm_prod (Eventually.of_forall hle)
  refine ⟨h1, ?_⟩
  have hμ : timePhase .whole 0 T =
      (volume.restrict (Icc 0 T)).prod (volume : Measure Phase) := by
    simp [timePhase, phase, space, Measure.volume_eq_prod]
  rw [hμ] at h1
  exact h1.integral_prod_left
end Matter
end

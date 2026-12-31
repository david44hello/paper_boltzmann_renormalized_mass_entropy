-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem slice_bound {g : State} {W : Gas} {C D : ℝ} (hd : ContDiff ℝ smoothOrder W)
    (hc : HasCompactSupport W) (hw : ∀ x v : V, fderiv ℝ W x v ≤ W x + C * ‖v‖^2)
    (hC : 0 ≤ C) (hg : Integrable g) (hp : ∀ᵐ p, 0 ≤ g p)
    (hwg : Integrable (fun p : Phase => g p * W p.1))
    (hi : Integrable (fun p : Phase => ‖p.2‖^2 * g p))
    (hv : Integrable (fun p : Phase => ‖p.2‖ * g p))
    (he : (∫ p : Phase, ‖p.2‖^2 * g p) ≤ D) :
    (∫ p : Phase, g p * fderiv ℝ W p.1 p.2) ≤ (∫ p : Phase, g p * W p.1) + C * D := by
  have hd1 : ContDiff ℝ 1 W := hd.of_le (by
    first
    | exact WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
    | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcont : Continuous (fderiv ℝ W) := hd1.continuous_fderiv (by
    first
    | exact le_rfl
    | exact WithTop.coe_ne_coe.mpr (one_ne_zero : (1 : ℕ∞) ≠ 0)
    | exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0)
    | simp)
  obtain ⟨M₀, hM₀⟩ := IsCompact.exists_bound_of_continuousOn hc hcont.continuousOn
  set M := max M₀ 0
  have hM : ∀ x : V, ‖fderiv ℝ W x‖ ≤ M := by
    intro x
    by_cases hx : x ∈ tsupport W
    · exact (hM₀ x hx).trans (le_max_left M₀ 0)
    · have hzero : W =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hx] with y hy
        by_contra h
        exact hy (subset_tsupport W h)
      have hfx : fderiv ℝ W x = 0 := by
        rw [hzero.fderiv_eq]
        simp
      rw [hfx, norm_zero]
      exact le_max_right M₀ 0
  have hcont_eval : Continuous (fun p : Phase => fderiv ℝ W p.1 p.2) :=
    (hcont.comp continuous_fst).clm_apply continuous_snd
  have hfw : Integrable (fun p : Phase => g p * fderiv ℝ W p.1 p.2) :=
    (hv.abs.const_mul M).mono'
      (hg.aestronglyMeasurable.mul hcont_eval.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by
        calc ‖g p * fderiv ℝ W p.1 p.2‖
            = ‖g p‖ * ‖fderiv ℝ W p.1 p.2‖ := norm_mul _ _
          _ ≤ ‖g p‖ * (‖fderiv ℝ W p.1‖ * ‖p.2‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ W p.1).le_opNorm p.2) (norm_nonneg _)
          _ ≤ ‖g p‖ * (M * ‖p.2‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hM p.1) (norm_nonneg _)) (norm_nonneg _)
          _ = M * (‖p.2‖ * |g p|) := by rw [Real.norm_eq_abs]; ring
          _ = M * |‖p.2‖ * g p| := by rw [abs_mul, abs_of_nonneg (norm_nonneg p.2)])
  have hae : ∀ᵐ p : Phase,
      g p * fderiv ℝ W p.1 p.2 ≤ g p * W p.1 + C * (‖p.2‖ ^ 2 * g p) := by
    filter_upwards [hp] with p hgp
    calc g p * fderiv ℝ W p.1 p.2
        ≤ g p * (W p.1 + C * ‖p.2‖ ^ 2) := mul_le_mul_of_nonneg_left (hw p.1 p.2) hgp
      _ = g p * W p.1 + C * (‖p.2‖ ^ 2 * g p) := by ring
  calc (∫ p : Phase, g p * fderiv ℝ W p.1 p.2)
      ≤ ∫ p : Phase, g p * W p.1 + C * (‖p.2‖ ^ 2 * g p) :=
        integral_mono_ae hfw (hwg.add (hi.const_mul C)) hae
    _ = (∫ p : Phase, g p * W p.1) + ∫ p : Phase, C * (‖p.2‖ ^ 2 * g p) :=
        integral_add hwg (hi.const_mul C)
    _ = (∫ p : Phase, g p * W p.1) + C * ∫ p : Phase, ‖p.2‖ ^ 2 * g p := by
        rw [integral_const_mul]
    _ ≤ (∫ p : Phase, g p * W p.1) + C * D :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC)
end Matter
end

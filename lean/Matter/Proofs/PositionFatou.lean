-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip
public import Matter.Proofs.FatouReal

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem moment_fatou {g : State} (hi : Integrable g) (hp : ∀ᵐ p, 0 ≤ g p)
    (w : ℕ → Gas) (hcont : ∀ n, Continuous (w n))
    (hb : ∀ n, ∃ C : ℝ, ∀ x, |posWeight (w n) x| ≤ C)
    (hl : ∀ x, ∀ᶠ n in atTop, w n x = 1)
    (M : ℝ) (hu : ∀ n, (∫ p, g p * posWeight (w n) p.1) ≤ M) :
    Integrable (fun p : Phase => ‖p.1‖^2 * g p) := by
  by_contra hno
  have hGi : ∀ n, Integrable (fun p : Phase => g p * posWeight (w n) p.1) volume := by
    intro n
    obtain ⟨C, hC⟩ := hb n
    have hc : Continuous (fun p : Phase => posWeight (w n) p.1) := by
      change Continuous (fun p : Phase => ‖p.1‖ ^ 2 * w n p.1 ^ 2)
      refine Continuous.mul ?_ ?_
      · exact (continuous_fst : Continuous (Prod.fst : Phase → V)).norm.pow 2
      · exact ((hcont n).comp (continuous_fst : Continuous (Prod.fst : Phase → V))).pow 2
    refine (hi.norm.const_mul C).mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc
      |g p| * |posWeight (w n) p.1| ≤ |g p| * C :=
        mul_le_mul_of_nonneg_left (hC p.1) (abs_nonneg _)
      _ = C * |g p| := mul_comm _ _
  have h0 : Integrable (fun _ : Phase => (0 : ℝ)) volume := by
    have h := hi.const_mul (0 : ℝ)
    simp only [zero_mul] at h
    exact h
  have hnonneg : ∀ n, ∀ᵐ p ∂volume, 0 ≤ g p * posWeight (w n) p.1 + (0 : ℝ) := by
    intro n
    refine hp.mono fun p hgp => ?_
    rw [add_zero, posWeight]
    exact mul_nonneg hgp (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlim : ∀ᵐ p ∂volume,
      Tendsto (fun n => g p * posWeight (w n) p.1) atTop (𝓝 (‖p.1‖ ^ 2 * g p)) := by
    refine Eventually.of_forall fun p => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl p.1] with n hn
    rw [posWeight, hn, one_pow, mul_one, mul_comm]
  have htop : Tendsto (fun n => ∫ p, g p * posWeight (w n) p.1) atTop atTop :=
    fatou_to_top (volume : Measure Phase) (fun n p => g p * posWeight (w n) p.1)
      (fun p => ‖p.1‖ ^ 2 * g p) (fun _ => 0) hGi h0 hnonneg hlim hno
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp htop (M + 1)).exists
  linarith [hu n]

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ChildTail
public import Matter.Proofs.ChildStrip
public import Matter.Proofs.ChildLayer

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Lemma 8.1 multiplied by the relative speed, allowing zero relative
speed. The only assumption on optical depth besides measurability is
the integrated triangle inequality. -/
theorem child_mean {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) (N : V → ℝ)
    (hN : Measurable N) (hn : ∀ u z, m * ‖u-z‖ ≤ N u + N z) (v w : V) :
    ENNReal.ofReal ‖v-w‖ * (∫⁻ σ, ENNReal.ofReal (flightTime N (left v w σ)) ∂angular) ≤
      ENNReal.ofReal (5 + 4 * Real.log (1/m)) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  by_cases he : v = w
  · simp [he]
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let G := fun σ => ‖v-w‖ * flightTime N (left v w σ)
  have hG : Measurable G := by unfold G flightTime left; fun_prop
  have hg : 0 ≤ᵐ[angular] G := Eventually.of_forall (fun σ => mul_nonneg hq.le (flight_nn _ _))
  have htail (t : ℝ) (ht : 0 < t) (σ : Direction) (hs : t < G σ) :
      |(left v w σ) 0| ≤ ‖v-w‖ / t ∧ N (left v w σ) ≤ ‖v-w‖ / t := by
    have hn' := hn (left v w σ) (left v w σ)
    rw [sub_self, norm_zero, mul_zero] at hn'
    exact flight_slow (abs_nonneg _) (by linarith) hq ht hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have heq : (fun σ => ENNReal.ofReal ‖v-w‖ *
      ENNReal.ofReal (flightTime N (left v w σ))) = fun σ => ENNReal.ofReal (G σ) :=
    funext fun _ => (ENNReal.ofReal_mul hq.le).symm
  rw [heq, lintegral_eq_lintegral_meas_lt angular hg hG.aemeasurable]
  refine child_layer hm hu _ (fun _ _ => prob_le_one) ?_ ?_
  · intro t ht
    exact (measure_mono (fun σ hσ => (htail t ht σ hσ).1)).trans (child_strip hq ht)
  · intro t ht
    exact (measure_mono (fun σ hσ => (htail t ht σ hσ).2)).trans (flight_cap hm N hn hq ht)

theorem depth_triangle (μ : Measure V) [IsFiniteMeasure μ]
    (h : Integrable (fun w => ‖w‖) μ) (u z : V) :
    μ.real univ * ‖u-z‖ ≤ (∫ w, ‖u-w‖ ∂μ) + (∫ w, ‖z-w‖ ∂μ) := by
  have hi (y : V) : Integrable (fun w => ‖y-w‖) μ :=
    ((integrable_const y).sub (integrable_norm_iff (μ := μ)
      (f := fun w => w) measurable_id.aestronglyMeasurable |>.mp h)).norm
  rw [← integral_add (hi u) (hi z), ← smul_eq_mul, ← integral_const]
  apply integral_mono (integrable_const _) ((hi u).add (hi z))
  intro w
  change ‖u-z‖ ≤ ‖u-w‖ + ‖z-w‖
  simpa only [dist_eq_norm, norm_sub_rev w z] using dist_triangle u w z

end Matter
end

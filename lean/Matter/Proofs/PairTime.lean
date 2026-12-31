-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.GeneralExchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private def timeWeight (γ : ℝ) (b : ℝ → ℝ) (a c : V) : ℝ :=
  ‖a‖ ^ γ * b (inner ℝ a c / (‖a‖ * ‖c‖))

private lemma time_relative_difference (v w : V) (σ : Direction) :
    left v w σ - right v w σ = ‖v - w‖ • σ.val := by
  have hd : v + w + ‖v - w‖ • σ.val - (v + w - ‖v - w‖ • σ.val) =
      (2 : ℝ) • (‖v - w‖ • σ.val) := by
    rw [two_smul]
    abel
  unfold left right
  rw [← smul_sub, hd, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma time_relative_norm (v w : V) (σ : Direction) :
    ‖left v w σ - right v w σ‖ = ‖v - w‖ := by
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  rw [time_relative_difference, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), hσ, mul_one]

private lemma time_angle (v w : V) (σ : Direction) :
    inner ℝ (v - w) (left v w σ - right v w σ) / (‖v - w‖ * ‖v - w‖) =
      inner ℝ (v - w) σ.val / ‖v - w‖ := by
  rw [time_relative_difference, inner_smul_right]
  by_cases hz : ‖v - w‖ = 0
  · simp [hz]
  · exact mul_div_mul_left _ _ hz

private lemma time_weights (γ : ℝ) (b : ℝ → ℝ) (v w : V) (σ : Direction) :
    timeWeight γ b (v - w) (left v w σ - right v w σ) = grad γ b v w σ ∧
    timeWeight γ b (left v w σ - right v w σ) (v - w) = grad γ b v w σ := by
  unfold timeWeight grad
  rw [time_relative_norm]
  constructor
  · rw [time_angle]
  · rw [real_inner_comm, time_angle]

theorem observe_time (γ : ℝ) (b : ℝ → ℝ) (g : Gas) (h : Quad → ℝ≥0∞)
    (hb : Measurable b) (hg : Measurable g) (hh : Measurable h) :
    observe (grad γ b) g (h ∘ flipTime) = observe (grad γ b) g h := by
  let F : V → V → V → V → ℝ≥0∞ := fun v w x y =>
    ENNReal.ofReal (timeWeight γ b (v - w) (x - y)) *
      h ((g v, g w), (g x, g y))
  have hF : Measurable (fun p : (V × V) × (V × V) =>
      F p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hi : Continuous (fun p : (V × V) × (V × V) =>
        inner ℝ (p.1.1 - p.1.2) (p.2.1 - p.2.2)) := by
      fun_prop
    have hd : Continuous (fun p : (V × V) × (V × V) =>
        ‖p.1.1 - p.1.2‖ * ‖p.2.1 - p.2.2‖) := by
      fun_prop
    have hp : Measurable (fun p : (V × V) × (V × V) =>
        ‖p.1.1 - p.1.2‖ ^ γ) := by
      fun_prop
    have hpair : Measurable (fun p : V × V => (g p.1, g p.2)) :=
      (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
    have hq : Measurable (fun p : (V × V) × (V × V) =>
        ((g p.1.1, g p.1.2), (g p.2.1, g p.2.2))) :=
      (hpair.comp measurable_fst).prodMk (hpair.comp measurable_snd)
    exact (hp.mul (hb.comp (hi.measurable.div hd.measurable))).ennreal_ofReal.mul
      (hh.comp hq)
  have h₁ (v w : V) (σ : Direction) :=
    (time_weights γ b v w σ).1
  have h₂ (v w : V) (σ : Direction) :=
    (time_weights γ b v w σ).2
  simpa only [F, h₁, h₂, observe, Function.comp_apply, flipTime, valuesAt] using
    (unweighted_exchange F hF).symm

end Matter
end

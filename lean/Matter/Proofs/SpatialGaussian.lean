-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def confinement (Ω : Region) (p : Phase) : ℝ :=
  match Ω with
  | .whole => ‖p.1‖^2 + ‖p.2‖^2
  | .box _ => ‖p.2‖^2

private lemma gaussian_half_integrable :
    Integrable (fun x : V => Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
  have hpos : 0 < ∫ x : V, Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (b := (1 / 2 : ℝ))] <;>
      positivity
  by_contra h
  exact hpos.ne' (integral_undef h)

private lemma cube_volume_lt_top : volume cube < ⊤ := by
  have hsub : cube ⊆ Metric.closedBall (0 : V) 3 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs (i : Fin 3) : (x i) ^ 2 ≤ (1 : ℝ) := by
      have hi : x i ∈ Ico (0 : ℝ) 1 := hx i
      nlinarith [hi.1, hi.2]
    have hsq : ‖x‖ ^ 2 ≤ (3 : ℝ) := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      linarith [hs 0, hs 1, hs 2]
    nlinarith [sq_nonneg (‖x‖ - 3)]
  exact (measure_mono hsub).trans_lt
    (isCompact_closedBall (0 : V) 3).measure_lt_top

theorem gaussian_confinement (Ω : Region) :
    Integrable (fun p => Real.exp (-confinement Ω p / 2)) (phase Ω) := by
  cases Ω with
  | whole =>
    refine (gaussian_half_integrable.mul_prod gaussian_half_integrable).congr
      (Eventually.of_forall ?_)
    intro p
    change Real.exp (-(1 / 2 : ℝ) * ‖p.1‖ ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖p.2‖ ^ 2) =
      Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)
    rw [← Real.exp_add]
    congr 1
    ring
  | box d =>
    haveI : IsFiniteMeasure (volume.restrict cube) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact cube_volume_lt_top
    have hc : Integrable (fun _ : V => (1 : ℝ)) (volume.restrict cube) :=
      integrable_const _
    refine (hc.mul_prod gaussian_half_integrable).congr
      (Eventually.of_forall ?_)
    intro p
    change 1 * Real.exp (-(1 / 2 : ℝ) * ‖p.2‖ ^ 2) =
      Real.exp (-(‖p.2‖ ^ 2) / 2)
    rw [one_mul]
    congr 1
    ring

theorem weighted_integral (Ω : Region) (g : State)
    (he : Integrable (fun p : Phase => ‖p.2‖^2 * g p) (phase Ω))
    (hx : PositionMoment Ω g) :
    Integrable (fun p => g p * confinement Ω p) (phase Ω) := by
  cases Ω with
  | whole =>
    refine ((hx rfl).add he).congr (Eventually.of_forall ?_)
    intro p
    change ‖p.1‖ ^ 2 * g p + ‖p.2‖ ^ 2 * g p =
      g p * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
    ring
  | box d =>
    refine he.congr (Eventually.of_forall ?_)
    intro p
    exact mul_comm (‖p.2‖ ^ 2) (g p)

end Matter
end

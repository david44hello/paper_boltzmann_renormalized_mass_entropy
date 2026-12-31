-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.OscRotate
public import Matter.Proofs.ApproxInitial
public import Matter.Proofs.ApproxRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

/-- The diagonal is immaterial for the collision balance. -/
def coeff (A : ℝ → ℝ) (v : V) := if v = 0 then 0 else A ‖v‖

def major (r : ℝ) := 1 + r ^ (-(2:ℝ))

theorem major_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ major r := by unfold major; positivity

structure Model where
  A : ℝ → ℝ
  c : ℝ
  pos : 0 < c
  nn : ∀ v, 0 ≤ coeff A v
  meas : Measurable (coeff A)
  mean : ∀ (v : V) (r : ℝ), 0 < r →
    (∫⁻ σ : Direction, ENNReal.ofReal (coeff A (v - r • σ.val)) ∂angular) ≤
      ENNReal.ofReal (c * major r)

def Model.B (u : Model) : Kernel := fun v w _ => u.A ‖v-w‖

theorem major_le {r z γ : ℝ} (hr : 0 < r) (hz : r ≤ z)
    (hg : -2 ≤ γ) (hn : γ ≤ 0) : z ^ γ ≤ major r := by
  refine (Real.rpow_le_rpow_of_nonpos hr hz hn).trans ?_
  rcases le_total r 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge hr h hg).trans (le_add_of_nonneg_left zero_le_one)
  exact (Real.rpow_le_one_of_one_le_of_nonpos h hn).trans
    (le_add_of_nonneg_right (by positivity))

def oscillatingModel : Model where
  A := osc
  c := 16
  pos := by norm_num
  nn := freq_nn
  meas := freq_meas
  mean := by
    intro v r hr
    refine (osc_mean v hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (by norm_num)))
    have hm := le_max_right ‖v‖ r
    rcases le_total (max ‖v‖ r) 1 with h|h
    · refine (osc_upper (hr.trans_le hm) h).trans ?_
      rw [one_div,← Real.rpow_neg_one]
      exact major_le hr hm (by norm_num) (by norm_num)
    rw [osc_shape.2.2.1 _ h]
    exact le_add_of_nonneg_right (by positivity)

theorem Model.off (u : Model) {v : V} (hv : v ≠ 0) : coeff u.A v = u.A ‖v‖ :=
  ite_eq_right hv

theorem Model.rotate (u : Model) {μ : Measure V} [IsFiniteMeasure μ] (h : Isotropic μ)
    {w : V} (hw : w ≠ 0) :
    (∫⁻ v, ENNReal.ofReal (coeff u.A (v-w)) ∂μ) ≤
      ENNReal.ofReal (u.c * major ‖w‖) * μ univ := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let F := fun (σ : Direction) (v : V) => ENNReal.ofReal (coeff u.A (v - ‖w‖ • σ.val))
  have hm : Measurable (Function.uncurry F) :=
    (u.meas.comp (by fun_prop : Measurable (fun p : Direction × V =>
      p.2 - ‖w‖ • p.1.val))).ennreal_ofReal
  have hp := norm_pos_iff.mpr hw
  have hr (σ : Direction) : (∫⁻ v, F σ v ∂μ) =
      ∫⁻ v, ENNReal.ofReal (coeff u.A (v-w)) ∂μ := by
    obtain ⟨R,hR⟩ : ∃ R : V ≃ₗᵢ[ℝ] V, R w = ‖w‖ • σ.val :=
      ⟨_, Submodule.reflection_sub (scaled_radius hp σ).symm⟩
    have hu : Measurable (F σ) := hm.of_uncurry_left
    have he := lintegral_map (μ := μ) hu R.continuous.measurable
    rw [h R] at he
    rw [he]
    apply lintegral_congr
    intro v
    have ht : R (v-w) = 0 ↔ v-w = 0 := by simp [sub_eq_zero]
    simp only [F,← hR,← map_sub,coeff,ht,LinearIsometryEquiv.norm_map]
  have he : (∫⁻ σ, ∫⁻ v, F σ v ∂μ ∂angular) =
      ∫⁻ v, ENNReal.ofReal (coeff u.A (v-w)) ∂μ := by
    simp_rw [hr]
    simp
  rw [← he,lintegral_lintegral_swap hm.aemeasurable,← lintegral_const]
  exact lintegral_mono fun v => u.mean v _ hp

end Recover

end Matter
end

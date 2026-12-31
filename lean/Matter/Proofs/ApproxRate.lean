-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxProbe

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {C : ℝ} {φ : Gas}

def rate (φ : Gas) (μ : Measure V) := ∫ x, k φ x ∂trials μ
def rateN (n : ℕ) (φ : Gas) (μ : Measure V) := ∫ x, kN n φ x ∂trials μ

theorem k_bounds (h : Probe φ C) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, |k φ x| ≤ B) ∧ ∀ n x, |kN n φ x| ≤ B := by
  obtain ⟨M,hM⟩ := h.bounded
  have hC := h.nn
  have h0 := (abs_nonneg _).trans (hM 0)
  have hb (x : Triple) : |k φ x| ≤ C + 4*M := by
    rcases le_total (speed x) 1 with hz|hz
    · exact (k_small h x hz).trans
        ((mul_le_of_le_one_right hC hz).trans (le_add_of_nonneg_right (by positivity)))
    rw [k,osc_shape.2.2.1 _ hz,one_mul,diff]
    obtain ⟨l₁,u₁⟩ := abs_le.mp (hM (v₁ x))
    obtain ⟨l₂,u₂⟩ := abs_le.mp (hM (v₂ x))
    obtain ⟨l₃,u₃⟩ := abs_le.mp (hM (v₃ x))
    obtain ⟨l₄,u₄⟩ := abs_le.mp (hM (v₄ x))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨C + 4*M, by positivity, hb, fun n x => ?_⟩
  unfold kN trunc
  split
  · exact hb x
  · rw [zero_mul,abs_zero]; positivity

theorem kN_meas (h : Probe φ C) (n : ℕ) : Measurable (kN n φ) :=
  ((trunc_meas n).comp speed_cont.measurable).mul (diff_cont h.cont).measurable

theorem int_bdd {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f ν :=
  (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)

theorem int_bound {μ : Measure V} [IsFiniteMeasure μ] {f : Triple → ℝ}
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |∫ x, f x ∂trials μ| ≤ B * (μ.real univ)^2 := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let : IsFiniteMeasure (trials μ) := by unfold trials; infer_instance
  have he : (trials μ).real univ = (μ.real univ)^2 := by
    rw [trials,← univ_prod_univ,measureReal_prod_prod,← univ_prod_univ,
      measureReal_prod_prod, show angular.real univ = 1 from probReal_univ, mul_one, pow_two]
  rw [← he, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ hb)

theorem rate_bound (h : Probe φ C) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (μ : Measure V) [IsFiniteMeasure μ] (n : ℕ), |rateN n φ μ| ≤ B * (μ.real univ)^2 := by
  obtain ⟨B,hB,_,hb⟩ := k_bounds h
  exact ⟨B,hB,fun _ _ n => int_bound (hb n)⟩

theorem rate_error (h : Probe φ C) (n : ℕ) (μ : Measure V) [IsFiniteMeasure μ] :
    |rateN n φ μ - rate φ μ| ≤ C * scale n * (μ.real univ)^2 := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let : IsFiniteMeasure (trials μ) := by unfold trials; infer_instance
  obtain ⟨B,_,hb,hN⟩ := k_bounds h
  unfold rateN rate
  rw [← integral_sub (int_bdd (kN_meas h n) (hN n)) (int_bdd (k_cont h).measurable hb)]
  exact int_bound (k_error h n)

theorem step_test {μ : Measure V} [IsFiniteMeasure μ] {n : ℕ} {δ j : ℝ}
    (hp : Permit (μ.real univ) (fun z => δ * trunc n z)) (hj : 0 ≤ j) (h : Probe φ C) :
    (∫ v, φ v ∂step μ (fun z => δ * trunc n z) j) =
      (∫ v, φ v ∂μ) + j * φ 0 + δ/2 * rateN n φ μ := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let : IsFiniteMeasure (trials μ) := by unfold trials; infer_instance
  obtain ⟨M,hM⟩ := h.bounded
  have hm := h.cont.measurable
  have he := (step_formula hp hj hm (int_bdd hm hM)
    (int_bdd (hm.comp meas₃) (fun _ => hM _))
    (int_bdd (hm.comp meas₄) (fun _ => hM _))).2
  have heq : (fun x => δ * trunc n (speed x) * diff φ x) =
      fun x => δ * kN n φ x := funext fun x => mul_assoc _ _ _
  rw [he,heq,integral_const_mul]
  unfold rateN
  ring

end Approx

end Matter
end

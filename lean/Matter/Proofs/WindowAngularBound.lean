-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem angular_window_le {χ : Gas} {r : ℝ} (h : Window χ r)
    (v w : V) (M : ℝ) (hm : 0 ≤ M)
    (hl : angular {σ | ‖left v w σ‖ ≤ 2*r} ≤ ENNReal.ofReal M)
    (hr : angular {σ | ‖right v w σ‖ ≤ 2*r} ≤ ENNReal.ofReal M) :
    (∫ σ : Direction, χ (left v w σ) + χ (right v w σ) ∂angular) ≤ 2*M := by
  letI : IsProbabilityMeasure angular :=
    Exchange.instIsProbabilityMeasureSphereProb
  have bound (f : Direction → V) (hf : Continuous f)
      (hM : angular {σ | ‖f σ‖ ≤ 2*r} ≤ ENNReal.ofReal M) :
      Integrable (fun σ => χ (f σ)) angular ∧
        (∫ σ, χ (f σ) ∂angular) ≤ M := by
    let s : Set Direction := {σ | ‖f σ‖ ≤ 2*r}
    have hs : MeasurableSet s :=
      measurableSet_le hf.norm.measurable measurable_const
    have hi : Integrable (fun σ => χ (f σ)) angular := by
      refine (integrable_const (μ := angular) (1 : ℝ)).mono'
        (h.regular.2.1.continuous.comp hf).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun σ => ?_
      change ‖χ (f σ)‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (h.range (f σ)).1]
      exact (h.range (f σ)).2
    refine ⟨hi, ?_⟩
    have hind : Integrable (s.indicator (fun _ => (1 : ℝ))) angular :=
      (integrable_const (μ := angular) (1 : ℝ)).indicator hs
    calc
      (∫ σ, χ (f σ) ∂angular) ≤
          ∫ σ, s.indicator (fun _ => (1 : ℝ)) σ ∂angular := by
        refine integral_mono hi hind ?_
        intro σ
        by_cases hσ : σ ∈ s
        · rw [Set.indicator_of_mem hσ]
          exact (h.range (f σ)).2
        · rw [Set.indicator_of_notMem hσ]
          change ¬ ‖f σ‖ ≤ 2*r at hσ
          exact le_of_eq (h.outer (f σ) (lt_of_not_ge hσ).le)
      _ = angular.real s := by
        rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ M := by
        change (angular s).toReal ≤ M
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM).trans_eq
          (ENNReal.toReal_ofReal hm)
  have hleft : Continuous (left v w) := by
    unfold left
    fun_prop
  have hright : Continuous (right v w) := by
    unfold right
    fun_prop
  obtain ⟨il, bl⟩ := bound (left v w) hleft hl
  obtain ⟨ir, br⟩ := bound (right v w) hright hr
  rw [integral_add il ir]
  linarith only [bl, br]

end Matter
end

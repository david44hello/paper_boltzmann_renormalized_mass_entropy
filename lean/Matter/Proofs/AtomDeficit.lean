-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem weak_deficit {K : V → V → ℝ} {μ : Measure V} {B m κ : ℝ}
    (hf : μ univ ≠ ⊤) (hm : μ.real univ ≤ m) (hk : κ ≤ μ.real {0})
    (hB : 0 ≤ B) (h : ∀ v w, K v w ≤ B)
    (hi : Integrable (fun v => ∫ w, K v w ∂μ) μ) (hi' : ∀ v, Integrable (K v) μ) :
    κ * (∫ w, B - K 0 w ∂μ) ≤ B * m^2 - ∫ v, ∫ w, K v w ∂μ ∂μ := by
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hf⟩
  let D : V → ℝ := fun v => μ.real univ * B - ∫ w, K v w ∂μ
  have hD (v : V) : (∫ w, B - K v w ∂μ) = D v := by
    unfold D
    rw [integral_sub (integrable_const B) (hi' v), integral_const, smul_eq_mul]
  have hnonneg (v : V) : 0 ≤ D v := by
    rw [← hD v]
    exact integral_nonneg fun w => sub_nonneg.mpr (h v w)
  have hDi : Integrable D μ := (integrable_const (μ.real univ * B)).sub hi
  have hs : MeasurableSet ({0} : Set V) := measurableSet_singleton _
  have hatom : μ.real {0} * D 0 ≤ ∫ v, D v ∂μ := by
    calc
      μ.real {0} * D 0 =
          ∫ v, ({0} : Set V).indicator (fun _ => D 0) v ∂μ := by
            rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ v, D v ∂μ := by
        refine integral_mono ((integrable_const (D 0)).indicator hs) hDi ?_
        intro v
        by_cases hv : v = 0
        · subst v
          simp
        · simpa [hv] using hnonneg v
  have htotal : (∫ v, D v ∂μ) =
      B * (μ.real univ)^2 - ∫ v, ∫ w, K v w ∂μ ∂μ := by
    unfold D
    rw [integral_sub (integrable_const (μ.real univ * B)) hi,
      integral_const, smul_eq_mul]
    ring
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hsq : (μ.real univ)^2 ≤ m^2 := pow_le_pow_left₀ hμ hm 2
  rw [hD 0]
  calc
    κ * D 0 ≤ μ.real {0} * D 0 :=
      mul_le_mul_of_nonneg_right hk (hnonneg 0)
    _ ≤ ∫ v, D v ∂μ := hatom
    _ = B * (μ.real univ)^2 - ∫ v, ∫ w, K v w ∂μ ∂μ := htotal
    _ ≤ B * m^2 - ∫ v, ∫ w, K v w ∂μ ∂μ :=
      sub_le_sub (mul_le_mul_of_nonneg_left hsq hB) le_rfl

end Matter
end

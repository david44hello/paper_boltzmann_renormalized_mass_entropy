-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverMoment

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : ℝ → ℝ} {T : ℝ}

theorem finite_inputs (h : Family κ g J μ) (ht : 0 ≤ T) :
    IsFiniteMeasure (input κ (μ T) (history μ T)) ∧
      IsFiniteMeasure (output κ (law g) (history μ T)) := by
  let : IsFiniteMeasure (moment (μ T)) := moment_finite (h.en ht).1
  let : IsFiniteMeasure (moment (law g)) := moment_finite (initial_state h.init zero_injection).ki
  let : IsFiniteMeasure (leg κ (history μ T) v₁) := leg_finite h role₁ T
  let : IsFiniteMeasure (leg κ (history μ T) v₂) := leg_finite h role₂ T
  let : IsFiniteMeasure (leg κ (history μ T) v₃) := leg_finite h role₃ T
  let : IsFiniteMeasure (leg κ (history μ T) v₄) := leg_finite h role₄ T
  unfold input output
  constructor <;> infer_instance

theorem ScaleTest.int (hf : ScaleTest f) (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable f ν :=
  int_bdd hf.meas fun z => (abs_of_nonneg (hf.nn z)).trans_le (hf.upper z)

theorem balance_moment (h : Family κ g J μ) (ht : 0 ≤ T) (hf : ScaleTest f)
    (hw : RadialTest (weigh f)) :
    (∫ z, f z ∂input κ (μ T) (history μ T)) = ∫ z, f z ∂output κ (law g) (history μ T) := by
  let D := history μ T
  let A := fun q t => ∫ x, pay κ q f x ∂trials (μ t)
  have hA {q} (hq : Role q) : IntegrableOn (A q) (Icc 0 T) := (leg_eval h T hq hf).1
  have hj {q} (hq : Role q) : (∫ z, f z ∂leg κ D q) = ∫ t in Icc 0 T, A q t :=
    (leg_eval h T hq hf).2
  have i₁ := hA role₁
  have i₂ := hA role₂
  have i₃ := hA role₃
  have i₄ := hA role₄
  have ia : IntegrableOn (fun t => A v₃ t + A v₄ t) (Icc 0 T) := i₃.add i₄
  have ib : IntegrableOn (fun t => A v₁ t + A v₂ t) (Icc 0 T) := i₁.add i₂
  have hr : (∫ t in Icc 0 T, weakRate κ.A (weigh f) (μ t)) =
      ∫ t in Icc 0 T, (A v₃ t + A v₄ t) - (A v₁ t + A v₂ t) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => rate_eq h ht.1 hf hw
  rw [integral_sub ia ib,integral_add i₃ i₄,integral_add i₁ i₂] at hr
  have he := (h.weak.balance _ hw T ht).2
  have hz : weigh f 0 = 0 := by simp [weigh]
  rw [hz,zero_mul,add_zero,hr,← law_int h.init] at he
  let : IsFiniteMeasure (moment (μ T)) := moment_finite (h.en ht).1
  let : IsFiniteMeasure (moment (law g)) := moment_finite (initial_state h.init zero_injection).ki
  have ih {q} (hq : Role q) : Integrable f (leg κ D q) := by
    let : IsFiniteMeasure (leg κ D q) := leg_finite h hq T
    exact hf.int _
  have it := hf.int (moment (μ T))
  have i0 := hf.int (moment (law g))
  change (∫ z, f z ∂input κ (μ T) D) = ∫ z, f z ∂output κ (law g) D
  rw [input,output,integral_add_measure (it.add_measure it) ((ih role₁).add_measure (ih role₂)),
    integral_add_measure (i0.add_measure i0) ((ih role₃).add_measure (ih role₄)),
    integral_add_measure it it,integral_add_measure i0 i0,
    integral_add_measure (ih role₁) (ih role₂), integral_add_measure (ih role₃) (ih role₄),
    hj role₁,hj role₂,hj role₃,hj role₄,moment_int _ hf,moment_int _ hf]
  linarith only [he]

end Recover

end Matter
end

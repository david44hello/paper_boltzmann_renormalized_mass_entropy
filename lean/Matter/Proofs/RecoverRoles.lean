-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverFamily

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

structure Role (q : Triple → V) : Prop where
  meas : Measurable q
  bound : ∀ x, e (q x) ≤ e (v₁ x) + e (v₂ x)

theorem role₁ : Role v₁ := ⟨meas₁,fun x => le_add_of_nonneg_right (e_nn _)⟩
theorem role₂ : Role v₂ := ⟨meas₂,fun x => le_add_of_nonneg_left (e_nn _)⟩
theorem role₃ : Role v₃ :=
  ⟨meas₃,fun x => (le_add_of_nonneg_right (e_nn (v₄ x))).trans_eq
    (conservation_energy x.1.1 x.1.2 x.2)⟩
theorem role₄ : Role v₄ :=
  ⟨meas₄,fun x => (le_add_of_nonneg_left (e_nn (v₃ x))).trans_eq
    (conservation_energy x.1.1 x.1.2 x.2)⟩

def density (κ : Model) (q : Triple → V) (x : Triple) := ENNReal.ofReal (e (q x) * factor κ x)

theorem Role.density_meas (κ : Model) {q : Triple → V} (hq : Role q) : Measurable (density κ q) :=
  ((e_cont.measurable.comp hq.meas).mul (factor_meas κ)).ennreal_ofReal

theorem cost_le (κ : Model) {q : Triple → V} (hq : Role q) (μ : Measure V) :
    cost κ μ q ≤ cost κ μ v₁ + cost κ μ v₂ := by
  change (∫⁻ x, density κ q x ∂trials μ) ≤ (∫⁻ x, density κ v₁ x ∂trials μ) +
    ∫⁻ x, density κ v₂ x ∂trials μ
  rw [← lintegral_add_left (role₁.density_meas κ)]
  apply lintegral_mono
  intro x
  dsimp only [density]
  rw [← ENNReal.ofReal_add (mul_nonneg (e_nn _) (factor_nn κ _))
    (mul_nonneg (e_nn _) (factor_nn κ _)), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hq.bound x) (factor_nn κ _))

def history (μ : ℝ → Measure V) (T : ℝ) :=
  (volume.restrict (Icc 0 T)).bind (batches μ)

def leg (κ : Model) (ν : Measure Triple) (q : Triple → V) :=
  (ν.withDensity (density κ q)).map (e ∘ q)

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {q : Triple → V} {T t : ℝ}

theorem uniform_cost (h : Family κ g J μ) (hq : Role q) (ht : t ∈ Icc 0 T) :
    cost κ (μ t) q ≤ 2 * ENNReal.ofReal (κ.c*(mass g + J T + energy g)) *
      ENNReal.ofReal (mass g + J T) := by
  let : IsFiniteMeasure (μ t) := h.fin ht.1
  let : NullSingletonClass (μ t) := h.np ht.1
  obtain ⟨hi,he⟩ := h.en ht.1
  obtain ⟨h1,h2⟩ := both_costs κ (h.weak.radial _ ht.1) hi
  have hb := h.mass_bound ht
  refine (cost_le κ hq _).trans ((add_le_add h1 h2).trans ?_)
  rw [← two_mul,← mul_assoc,he]
  refine mul_le_mul' (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by positivity)) ?_
  · exact mul_le_mul_of_nonneg_left (by linarith only [hb]) κ.pos.le
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (ENNReal.toReal_nonneg.trans hb)).mpr hb

theorem history_finite (h : Family κ g J μ) (hq : Role q) (T : ℝ) :
    (∫⁻ x, density κ q x ∂history μ T) ≠ ⊤ := by
  rw [history,Measure.lintegral_bind h.meas_trials.aemeasurable (hq.density_meas κ).aemeasurable]
  let B := 2 * ENNReal.ofReal (κ.c*(mass g + J T + energy g)) * ENNReal.ofReal (mass g + J T)
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc 0 T, B) ?_ ?_
  · rw [setLIntegral_const]
    unfold B
    finiteness
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [batches,frozen_eq ht.1]
  exact uniform_cost h hq ht

theorem leg_finite (h : Family κ g J μ) (hq : Role q) (T : ℝ) :
    IsFiniteMeasure (leg κ (history μ T) q) := by
  let : IsFiniteMeasure ((history μ T).withDensity (density κ q)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr (history_finite h hq T)
  unfold leg
  infer_instance

end Recover

end Matter
end

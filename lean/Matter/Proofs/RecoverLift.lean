-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverKernel
public import Matter.Proofs.MaxwellData
public import Matter.Proofs.RecoverIsotropic

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}

theorem finite_of_map {ν : Measure V} (h : IsFiniteMeasure (ν.map e)) :
    IsFiniteMeasure ν := by
  constructor
  simpa only [Measure.map_apply e_cont.measurable MeasurableSet.univ, preimage_univ]
    using measure_lt_top (ν.map e) univ

theorem gaussian_ac : (volume : Measure V) ≪ law (Maxwell 1 1 0) := by
  apply withDensity_absolutelyContinuous' (Measurable.ennreal_ofReal (by unfold Maxwell; fun_prop)).aemeasurable
  exact ae_of_all _ fun v => (ENNReal.ofReal_pos.mpr (by unfold Maxwell; positivity)).ne'

theorem radial_lift (h : Family κ g J μ) :
    ∃ D : ℝ → V → ℝ≥0∞, Measurable (Function.uncurry D) ∧
      (∀ t v w, ‖v‖ = ‖w‖ → D t v = D t w) ∧
      ∀ t ≥ 0, volume.withDensity (D t) = μ t := by
  let M := Maxwell 1 1 0
  let ρ := law M
  let ν := fun t => (frozen μ t).map e
  have : IsFiniteMeasure ρ := (initial_state gaussian_initial.1 zero_injection).fin
  have hm : Measurable ν := (Measure.measurable_map e e_cont.measurable).comp h.meas
  have hf (t) : IsFiniteMeasure (ν t) := by
    have : IsFiniteMeasure (frozen μ t) := h.fin (le_max_right t 0)
    unfold ν
    infer_instance
  have ha (t) : ν t ≪ ρ.map e := by
    refine (energy_ac h (le_max_right t 0)).trans ?_
    apply Measure.AbsolutelyContinuous.mk
    intro S hs hS
    rw [Measure.map_apply e_cont.measurable hs] at hS ⊢
    exact gaussian_ac hS
  obtain ⟨d,hd,he⟩ := common_density hm hf ha
  let D := fun t v => ENNReal.ofReal (M v) * d t (e v)
  have hM : Measurable (fun v => ENNReal.ofReal (M v)) := by unfold M Maxwell; fun_prop
  have hD : Measurable (Function.uncurry D) :=
    (hM.comp measurable_snd).mul (hd.comp (measurable_fst.prodMk (e_cont.measurable.comp measurable_snd)))
  have hR (t : ℝ) (v w : V) (hv : ‖v‖ = ‖w‖) : D t v = D t w := by
    simp [D,M,Maxwell,e,hv]
  refine ⟨D,hD,hR,fun t ht => ?_⟩
  have eq : (volume.withDensity (D t)).map e = (μ t).map e := by
    have hd' : Measurable (d t) := hd.of_uncurry_left
    rw [show volume.withDensity (D t) = ρ.withDensity (fun v => d t (e v)) from
      withDensity_mul _ hM (hd'.comp e_cont.measurable),lift_density ρ hd',he]
    unfold ν
    rw [frozen_eq ht]
  have := h.fin ht
  have : IsFiniteMeasure (volume.withDensity (D t)) := finite_of_map (by rw [eq]; infer_instance)
  apply iso_ext _ (h.weak.radial _ ht) eq
  intro R
  exact invariant_density R.measurePreserving
    (show Measurable (D t) from hD.of_uncurry_left).aemeasurable
    (ae_of_all _ fun v => hR t _ _ (R.norm_map v))

end Recover

end Matter
end

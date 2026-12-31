-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Slab

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

theorem density_meas {f : Profile} (hf : Borel f) :
    Measurable (fun x => dens (f x)) := by
  exact Measurable.lintegral_prod_right hf

theorem moment_meas {f : Profile} (hf : Borel f) :
    Measurable (fun x => moment (f x)) := by
  have h : Measurable (fun p : ℝ × V => speed p.2 * f p.1 p.2) :=
    measurable_snd.norm.ennreal_ofReal.mul hf
  exact h.lintegral_prod_right'

theorem rate_meas {f : Profile} (hf : Borel f) :
    Borel (fun x => rate (f x)) := by
  let G := fun p : (ℝ × V) × V => speed (p.1.2-p.2) * f p.1.1 p.2
  have h : Measurable G :=
    (show Measurable (fun p : (ℝ × V) × V => speed (p.1.2-p.2)) by unfold speed; fun_prop).mul
      (hf.comp (show Measurable (fun p : (ℝ × V) × V => (p.1.1,p.2)) by fun_prop))
  exact h.lintegral_prod_right'

theorem tagged_meas {f u : Profile} (hf : Borel f) (hu : Borel u) :
    Borel (fun x => tagged (f x) (u x)) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let G := fun p : ((ℝ × V) × V) × Direction =>
    speed (p.1.1.2 - p.1.2) *
      (u p.1.1.1 (left p.1.1.2 p.1.2 p.2) * f p.1.1.1 (right p.1.1.2 p.1.2 p.2))
  have hq : Measurable (fun p : ((ℝ × V) × V) × Direction => speed (p.1.1.2-p.1.2)) := by
    unfold speed; fun_prop
  have hl : Measurable (fun p : ((ℝ × V) × V) × Direction =>
      (p.1.1.1, left p.1.1.2 p.1.2 p.2)) := by unfold left; fun_prop
  have hr : Measurable (fun p : ((ℝ × V) × V) × Direction =>
      (p.1.1.1, right p.1.1.2 p.1.2 p.2)) := by unfold right; fun_prop
  have h : Measurable G := hq.mul ((hu.comp hl).mul (hf.comp hr))
  exact (h.lintegral_prod_right' (ν := angular)).lintegral_prod_right'

theorem depth_meas {ν : ℝ → V → ℝ} (hν : Measurable (Function.uncurry ν)) :
    Measurable (fun p : (ℝ × ℝ) × V => depth ν p.1.1 p.1.2 p.2) := by
  classical
  let S := {p : ((ℝ × ℝ) × V) × ℝ | p.2 ∈ uIcc p.1.1.1 p.1.1.2}
  have hs : MeasurableSet S := by
    have hx : Measurable (fun p : ((ℝ × ℝ) × V) × ℝ => p.1.1.1) := by fun_prop
    have hy : Measurable (fun p : ((ℝ × ℝ) × V) × ℝ => p.1.1.2) := by fun_prop
    exact (measurableSet_le (hx.min hy) measurable_snd).inter
      (measurableSet_le measurable_snd (hx.max hy))
  have hk : Measurable (fun p : ((ℝ × ℝ) × V) × ℝ => (p.2,p.1.2)) := by fun_prop
  have h := ((hν.comp hk).indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  convert h.measurable using 1
  funext p
  rw [depth, pathMass, ← integral_indicator measurableSet_uIcc]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp [S, Set.indicator, Function.uncurry])

end Slab

end Matter
end

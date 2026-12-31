-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverTime

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem Solution.rhs_meas (h : Solution κ g J μ f) : Measurable (fun p : ℝ × V => rhs κ f p.2 p.1) :=
  (h.rm true).ennreal_toReal.sub (h.rm false).ennreal_toReal

theorem Solution.chart (h : Solution κ g J μ f) :
    Measurable (fun p : ℝ × V => f 0 p.2 + ∫ s in Icc 0 p.1, rhs κ f p.2 s) := by
  have hm : Measurable (fun x : (ℝ × V) × ℝ => rhs κ f x.1.2 x.2) :=
    h.rhs_meas.comp (measurable_snd.prodMk measurable_fst.snd)
  have hs : MeasurableSet {x : (ℝ × V) × ℝ | x.2 ∈ Icc 0 x.1.1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hi : Measurable (fun x : (ℝ × V) × ℝ =>
      (Icc 0 x.1.1).indicator (rhs κ f x.1.2) x.2) := by
    convert hm.indicator hs using 1
    funext p
    by_cases hp : p.2 ∈ Icc 0 p.1.1 <;> simp only [Set.indicator,mem_setOf_eq,hp,↓reduceIte]
  simp_rw [← integral_indicator measurableSet_Icc]
  exact ((h.slice 0).comp measurable_snd).add hi.stronglyMeasurable.integral_prod_right'.measurable

theorem Solution.rep (h : Solution κ g J μ f) (T : ℝ) :
    ∀ᵐ v, ∀ᵐ t ∂volume.restrict (Icc 0 T), f t v = path κ f v t := by
  have he : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ v,
      f t v = f 0 v + ∫ s in Icc 0 t, rhs κ f v s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [path,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]
      using h.duhamel ht.1
  have hs := Measure.ae_ae_comm (p := fun t v => f t v = f 0 v + ∫ s in Icc 0 t, rhs κ f v s)
    (measurableSet_eq_fun h.joint h.chart) |>.mp he
  filter_upwards [hs] with v hv
  filter_upwards [hv, ae_restrict_mem measurableSet_Icc] with t he' ht
  rwa [path,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]

theorem Solution.path_ac (h : Solution κ g J μ f) (ht : 0 ≤ T) :
    ∀ᵐ v, AbsolutelyContinuousOnInterval (path κ f v) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (path κ f v) (rhs κ f v t) t := by
  filter_upwards [h.time_rhs ht] with v hv
  have hi := hv.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  refine ⟨ac_comp_smooth hi (g := fun z => f 0 v + z) (by fun_prop),?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hv.ae_hasDerivAt_integral] with t hder hmem
  exact (hder (by rwa [uIcc_of_le ht]) 0 (by simp)).const_add (f 0 v)

end Recover

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ScalarTrace

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {F : Trajectory} {h : Field}

def fieldRhs (h : Field) (x : ℝ) (v : V) :=
  (gainV (toProfile h) (toProfile h) v x -
    frequency (toProfile h) x v * h (x,v)) / v 0

def primitive (h : Field) (x : ℝ) (v : V) := depth (fieldRhs h) (-1) x v

/-- Set the integration constant by averaging over the three cells. -/
def valueOnLine (h : Field) (x : ℝ) (v : V) :=
  primitive h x v + (∫ z in Icc (-1:ℝ) 2, h (z,v) - primitive h z v) / 3

lemma Represents.value_meas (rep : Represents F h) :
    Measurable (Function.uncurry (valueOnLine h)) := by
  have hg : Measurable (fun p : ℝ × V => gainV (toProfile h) (toProfile h) p.2 p.1) :=
    Measurable.ennreal_toReal (tagged_meas rep.borel rep.borel)
  have hr : Measurable (Function.uncurry (fieldRhs h)) :=
    (hg.sub (rep.borel.freq.mul rep.measurable)).div
      (show Measurable (fun p : ℝ × V => p.2 0) by fun_prop)
  have hm : Measurable (Function.uncurry (primitive h)) := by
    have hm := (depth_meas hr).comp
      (show Measurable (fun p : ℝ × V => (((-1:ℝ),p.1),p.2)) by fun_prop)
    change Measurable (fun p : ℝ × V => depth (fieldRhs h) (-1) p.1 p.2)
    simpa only [Function.comp_def] using hm
  have hi : Measurable (fun p : V × ℝ => h (p.2,p.1) - primitive h p.2 p.1) :=
    (rep.measurable.comp measurable_swap).sub (hm.comp measurable_swap)
  have hc := (hi.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (-1:ℝ) 2))).measurable
  exact hm.add ((hc.comp measurable_snd).div_const 3)

lemma identify_line {v : V} {l : ℝ → ℝ} (h : Field)
    (hl : AbsolutelyContinuousOnInterval l (-1) 2)
    (hs : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 2),
      l z = h (z,v) ∧ HasDerivAt l (fieldRhs h z v) z)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) : valueOnLine h x v = l x := by
  have he (y) (hy : y ∈ Icc (-1:ℝ) 2) : primitive h y v = l y - l (-1) := by
    have hsub : uIcc (-1:ℝ) y ⊆ uIcc (-1:ℝ) 2 := by
      rw [uIcc_of_le hy.1,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2)]
      exact Icc_subset_Icc le_rfl hy.2
    have hi := (hl.mono hsub).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hy.1,← integral_Icc_eq_integral_Ioc] at hi
    rw [primitive,depth,pathMass,uIcc_of_le hy.1,← hi]
    apply integral_congr_ae
    have hle := ae_mono (Measure.restrict_mono (Icc_subset_Icc
      (le_refl (-1:ℝ)) hy.2) (le_refl (volume : Measure ℝ)))
    filter_upwards [hs.filter_mono hle] with z hz
    exact hz.2.deriv.symm
  have hc : (∫ z in Icc (-1:ℝ) 2, h (z,v) - primitive h z v) =
      ∫ _ in Icc (-1:ℝ) 2, l (-1) := by
    apply integral_congr_ae
    filter_upwards [hs, ae_restrict_mem measurableSet_Icc] with y h1 hy
    rw [← h1.1,he y hy]
    ring
  rw [valueOnLine,hc,he x hx,setIntegral_const,smul_eq_mul]
  norm_num [Measure.real,Real.volume_Icc]
  <;> ring

lemma Represents.regular (rep : Represents F h) (sol : Solution circle hard univ F)
    (st : Steady F) (lin : LinearTraces) :
    ∀ᵐ v : V, v 0 ≠ 0 ∧ ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l (-1) 2 ∧
      ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 2), l x = h (x,v) ∧ HasDerivAt l (fieldRhs h x v) x := by
  filter_upwards [rep.scalar_log sol st lin] with v hv
  obtain ⟨hc,l,ha,hl⟩ := hv
  refine ⟨hc, fun x => Real.exp (l x) - 1,
    ac_comp_smooth ha (g := fun s => Real.exp s - 1) (by fun_prop),?_⟩
  filter_upwards [hl] with x hx
  have hpos : 0 < 1 + h (x,v) := add_pos_of_pos_of_nonneg zero_lt_one (rep.nn _)
  have he : Real.exp (l x) = 1 + h (x,v) := by rw [hx.1,transportLog,Real.exp_log hpos]
  refine ⟨by rw [he]; ring,?_⟩
  have hd := hx.2.exp.sub_const (1:ℝ)
  rw [he] at hd
  convert hd using 1
  unfold fieldRhs transportSource
  dsimp only
  field_simp

end Slab

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.SlabRate
public import Matter.Proofs.SpatialMoments

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {F : Trajectory} {h : Field}

lemma section_bound (g : ℝ × V → ℝ≥0∞) (hg : Measurable g)
    (hi : (∫⁻ p : Phase, g (p.1 0,p.2) ∂phase circle) ≠ ⊤) :
    (∫⁻ x in Icc (0:ℝ) 1, ∫⁻ v, g (x,v)) ≠ ⊤ := by
  let D := fun x => ∫⁻ v, g (x,v)
  have hD : Measurable D := hg.lintegral_prod_right'
  have hf : Measurable (fun p : Phase => g (p.1 0,p.2)) :=
    hg.comp (show Measurable (fun p : Phase => (p.1 0,p.2)) by fun_prop)
  unfold phase at hi
  rw [lintegral_prod _ hf.aemeasurable] at hi
  have he := axis_cube.lintegral_comp hD
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc] at he
  exact he ▸ (show (∫⁻ x, D (x 0) ∂space circle) ≠ ⊤ from hi)

lemma three_cells {D : ℝ → ℝ≥0∞} (hd : Measurable D)
    (h0 : (∫⁻ z in Icc 0 1, D z) ≠ ⊤)
    (hp : ∀ n : ℤ, ∀ᵐ z, D z = D (z+n)) :
    (∫⁻ z in Icc (-1) 2, D z) ≠ ⊤ := by
  have hi (n : ℤ) : (∫⁻ z in Icc (n:ℝ) (1+n), D z) ≠ ⊤ := by
    have he := (measurePreserving_add_right (volume : Measure ℝ) (n:ℝ)).setLIntegral_comp_preimage
      (s := Icc n (1+n:ℝ)) measurableSet_Icc hd
    have hs : (fun z : ℝ => z+n) ⁻¹' Icc (n:ℝ) (1+n) = Icc 0 1 := by
      ext z; simp
    rw [hs] at he
    rw [← he, ← lintegral_congr_ae (ae_restrict_of_ae (hp n))]
    exact h0
  have h₁ : (∫⁻ z in Icc (-1:ℝ) 0, D z) ≠ ⊤ := by simpa using hi (-1)
  have h₂ : (∫⁻ z in Icc (1:ℝ) 2, D z) ≠ ⊤ := by
    have h := hi 1
    norm_num at h
    exact h
  have hs : Icc (-1:ℝ) 2 ⊆ (Icc (-1) 0 ∪ Icc 0 1) ∪ Icc 1 2 := by
    intro z hz
    simp only [mem_union,mem_Icc] at hz ⊢
    grind
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨h₁,h0⟩,h₂⟩) ?_
  exact (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans
    (add_le_add (lintegral_union_le _ _ _) le_rfl))

theorem Represents.medium (rep : Represents F h) (sol : Solution circle hard univ F)
    (he : totalEnergy circle (F 0) ≠ ⊤) : Medium (-1) 2 (toProfile h) := by
  let f := toProfile h
  have hi := sol.integrable 0 (mem_univ _)
  have hn := sol.nonneg 0 (mem_univ _)
  have hk := (integral_energy hi hn he).2
  have hle : phase circle ≤ (volume : Measure Phase) :=
    Measure.prod_mono (show space circle ≤ (volume : Measure V) from Measure.restrict_le_self) le_rfl
  have heq : F 0 =ᵐ[phase circle] liftField h := (rep.equal 0).filter_mono (ae_mono hle)
  constructor
  · norm_num
  · exact rep.borel
  · refine three_cells (density_meas rep.borel) ?_ ?_
    · refine section_bound (Function.uncurry f) rep.borel ?_
      have h' := hi.congr heq
      have hb := ofReal_integral_eq_lintegral_ofReal h'
        (Eventually.of_forall fun p => rep.nn _)
      exact hb.symm.trans_ne ENNReal.ofReal_ne_top
    · intro n
      filter_upwards [rep.periodic sol n] with x hx
      exact lintegral_congr_ae (hx.mono fun v hv => congrArg ENNReal.ofReal hv)
  · refine three_cells (moment_meas rep.borel) ?_ ?_
    · let G := fun p : ℝ × V => speed p.2 * f p.1 p.2
      have hm : Measurable G := (speed_meas.comp measurable_snd).mul rep.borel
      refine section_bound G hm ?_
      have h' : Integrable (fun p : Phase => ‖p.2‖ * liftField h p) (phase circle) :=
        hk.congr (heq.mono fun p he' => congrArg (‖p.2‖ * ·) he')
      have hb := ofReal_integral_eq_lintegral_ofReal h'
        (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (rep.nn _))
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at hb
      exact hb.symm.trans_ne ENNReal.ofReal_ne_top
    · intro n
      filter_upwards [rep.periodic sol n] with x hx
      apply lintegral_congr_ae
      filter_upwards [hx] with v hv
      simp only [toProfile, hv]

end Slab

end Matter
end

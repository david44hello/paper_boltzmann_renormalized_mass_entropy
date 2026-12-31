-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.AngleApprox
public import Matter.Proofs.AngleClose
public import Matter.Proofs.AngularAverage

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem angular_integral {f : ℝ → ℝ} (hm : Measurable f)
    (hi : IntegrableOn f (Ioo (-1:ℝ) 1)) {x : V} (hx : ‖x‖ = 1) :
    Integrable (fun σ : Direction => f (inner ℝ x σ.val)) angular ∧
    (∫ σ : Direction, f (inner ℝ x σ.val) ∂angular) =
      (1/2:ℝ) * ∫ t in Ioo (-1:ℝ) 1, f t := by
  let h := fun σ : Direction => inner ℝ x σ.val
  have hh : Measurable h := by unfold h; fun_prop
  have hmap : angular.map h =
      ENNReal.ofReal (1/2:ℝ) • (volume.restrict (Ioo (-1:ℝ) 1)) := by
    have h0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    simpa [hx,h] using angular_marginal x h0
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable hh.aemeasurable).mp
    rw [hmap]
    exact Integrable.smul_measure hi ENNReal.ofReal_ne_top
  · change (∫ σ, f (h σ) ∂angular) = _
    rw [← integral_map hh.aemeasurable hm.aestronglyMeasurable,hmap,integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),smul_eq_mul]

/-- The angular law assigns positive weight to common directions for
nearby incoming directions, even if the kernel vanishes on intervals. -/
theorem angle_overlap {b : ℝ → ℝ} (hb : AngularCutoff b) :
    ∃ (f : ℝ → ℝ) (δ : ℝ), Measurable f ∧ (∀ t, 0 < f t → 0 < b t) ∧
      0 < δ ∧ sharedDirections f δ := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  obtain ⟨f,A,hm,hp,hb',ha,hi,hA,g,hg,hg'⟩ := approximate_angle hb
  let e (t : ℝ) := |f t - g t|
  have he : Measurable e := (hm.sub hg.measurable).abs
  have he' : IntegrableOn e (Ioo (-1:ℝ) 1) :=
    (hi.sub (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).abs
  obtain ⟨δ,hd,hδ⟩ := approx_inner hg (show 0 < A/4 by positivity)
  refine ⟨f,δ,hm,hb',hd,?_⟩
  intro u v hu hv huv
  by_contra hn
  rw [not_frequently] at hn
  obtain ⟨hfu,hFu⟩ := angular_integral hm hi hu
  obtain ⟨hfv,hFv⟩ := angular_integral hm hi hv
  obtain ⟨heu,hEu⟩ := angular_integral he he' hu
  obtain ⟨hev,hEv⟩ := angular_integral he he' hv
  have hle : (∫ σ : Direction, f (inner ℝ u σ.val) + f (inner ℝ v σ.val) ∂angular) ≤
      ∫ σ : Direction, e (inner ℝ u σ.val) + e (inner ℝ v σ.val) + A/4 ∂angular := by
    refine integral_mono_ae (hfu.add hfv) ((heu.add hev).add (integrable_const _)) ?_
    filter_upwards [hn] with σ hσ
    have hgσ := abs_le.mp (hδ u v hu hv huv σ)
    generalize inner ℝ u σ.val = s at *
    generalize inner ℝ v σ.val = t at *
    have hf : f s ≤ 0 ∨ f t ≤ 0 := by
      by_contra! h
      exact hσ h
    change f s + f t ≤ |f s-g s| + |f t-g t| + A/4
    rcases hf with hh|hh
    · linarith [neg_le_abs (f s-g s),le_abs_self (f t-g t),hgσ.1]
    · linarith [le_abs_self (f s-g s),neg_le_abs (f t-g t),hgσ.2]
  have heuv : Integrable (fun σ : Direction => e (inner ℝ u σ.val) + e (inner ℝ v σ.val))
      angular := heu.add hev
  rw [integral_add hfu hfv,integral_add heuv (integrable_const _),
    integral_add heu hev,hFu,hFv,hEu,hEv,hA,integral_const,probReal_univ,one_smul] at hle
  unfold e at hle
  linarith

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LogProfile
public import Matter.Proofs.ScaleAC

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {F : Trajectory} {h : Field}

lemma full_segment {c : ℝ} (hc : c ≠ 0) {P : ℝ → ℕ → Prop}
    (hp : ∀ᵐ d : ℝ, ∀ n, P d n) :
    ∃ d : ℝ, ∃ n : ℕ, P d n ∧ Icc (-1:ℝ) 2 ⊆ uIcc (d+0*c) (d+n*c) := by
  have hs (a b : ℝ) (hab : a < b) : ∃ d ∈ Ioo a b, ∀ n, P d n := by
    by_contra h
    have hz : volume (Ioo a b) = 0 := measure_mono_null
      (show Ioo a b ⊆ {d | ¬ ∀ n, P d n} from fun d hd hp' => h ⟨d,hd,hp'⟩) (ae_iff.mp hp)
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
    linarith
  rcases lt_or_gt_of_ne hc with hc|hc
  · obtain ⟨d,⟨hd,_⟩,hh⟩ := hs 2 3 (by norm_num)
    obtain ⟨n,hn⟩ := exists_nat_gt ((-1-d)/c)
    have h₁ := (div_lt_iff_of_neg hc).mp hn
    refine ⟨d,n,hh n,?_⟩
    rw [uIcc_of_ge (by linarith : d+n*c ≤ d+0*c)]
    exact Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨d,⟨_,hd⟩,hh⟩ := hs (-2) (-1) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2-d)/c)
  have h₁ := (div_lt_iff₀ hc).mp hn
  refine ⟨d,n,hh n,?_⟩
  rw [uIcc_of_le (by linarith : d+0*c ≤ d+n*c)]
  exact Icc_subset_Icc (by linarith) (by linarith)

lemma inverse_ae {c d T : ℝ} (hc : c ≠ 0)
    (hs : Icc (-1:ℝ) 2 ⊆ uIcc (d+0*c) (d+T*c)) (hT : 0 ≤ T)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume.restrict (Icc 0 T), P t) :
    ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 2), P ((x-d)/c) := by
  have hm : QuasiMeasurePreserving (fun x : ℝ => (x-d)/c) volume volume := by
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)).comp
      (measurePreserving_add_right volume (-d)).quasiMeasurePreserving
    simpa only [Function.comp_def, div_eq_mul_inv, sub_eq_add_neg, smul_eq_mul,
      mul_comm c⁻¹] using h
  filter_upwards [ae_restrict_of_ae (hm.ae (ae_imp_of_ae_restrict hp)),
    ae_restrict_mem measurableSet_Icc] with x hx hxx
  apply hx
  have hi := hs hxx
  rcases lt_or_gt_of_ne hc with hc|hc
  · rw [uIcc_of_ge (by nlinarith : d+T*c ≤ d+0*c)] at hi
    rw [mem_Icc,le_div_iff_of_neg hc,div_le_iff_of_neg hc]
    constructor <;> linarith [hi.1,hi.2]
  · rw [uIcc_of_le (by nlinarith : d+0*c ≤ d+T*c)] at hi
    rw [mem_Icc,le_div_iff₀ hc,div_le_iff₀ hc]
    constructor <;> linarith [hi.1,hi.2]

lemma Represents.scalar_log (rep : Represents F h) (sol : Solution circle hard univ F)
    (st : Steady F) (lin : LinearTraces) :
    ∀ᵐ v : V, v 0 ≠ 0 ∧ ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l (-1) 2 ∧
      ∀ᵐ x ∂volume.restrict (Icc (-1:ℝ) 2), l x = transportLog h (x,v) ∧
        HasDerivAt l (transportSource h (x,v) / v 0) x := by
  let P := fun (v : V) (d : ℝ) (n : ℕ) =>
    ∃ g : ℝ → ℝ, AbsolutelyContinuousOnInterval g 0 n ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 (n:ℝ)), g t = transportLog h (d+t*v 0,v) ∧
        HasDerivAt g (transportSource h (d+t*v 0,v)) t
  have h₁ : ∀ᵐ p : Phase, ∀ n : ℕ, P p.2 (p.1 0) n :=
    ae_all_iff.mpr fun n => rep.linear_eq (restrict_univ sol n) st (by positivity) lin
  have h₂ : ∀ᵐ v : V, ∀ᵐ z : V, ∀ n, P v (z 0) n :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h₁)
  filter_upwards [h₂,ae_coord_ne] with v hv hc
  obtain ⟨d,n,⟨g,hg,hg'⟩,hs⟩ :=
    full_segment (P := P v) hc (from_axis (P := fun d => ∀ n, P v d n) hv)
  refine ⟨hc,fun x => g ((x-d)/v 0), (scale_line_ac hc hg).mono ?_,?_⟩
  · rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2)]
  filter_upwards [inverse_ae hc hs (by positivity) hg'] with x hx
  rw [show d + (x-d)/v 0 * v 0 = x by rw [div_mul_cancel₀ _ hc]; ring] at hx
  refine ⟨hx.1,?_⟩
  have hd : HasDerivAt (fun z => (z-d)/v 0) (1/v 0) x :=
    ((hasDerivAt_id' x).sub_const d).div_const _
  simpa only [Function.comp_def, mul_one_div] using hx.2.comp x hd

end Slab

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Overlap
public import Matter.Proofs.TurnPreserve
public import Matter.Proofs.PositivePost
public import Matter.EntropyInputs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem joint_angle {P : Phase → Direction → Prop}
    (hm : MeasurableSet {z : Phase × Direction | P z.1 z.2})
    (h : ∀ᵐ x, ∀ᵐ y, ∀ᵐ σ ∂angular, P (x,y) σ) :
    ∀ᵐ p, ∀ᵐ σ ∂angular, P p σ := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let A : Set (Phase × Direction) := {z | P z.1 z.2}
  have hme : MeasurableSet {p : Phase | ∀ᵐ σ ∂angular, P p σ} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left
      (ν := angular) (s := Aᶜ) hm.compl) measurable_const
  exact (Measure.ae_prod_iff_ae_ae hme).2 h

private def dirVec (p : Phase) := ‖p.1-p.2‖⁻¹ • (p.1-p.2)

private theorem active_pairs {γ : ℝ} {b f : ℝ → ℝ} {g : Gas}
    (hm : Measurable g) (hf : Measurable f) (hl : ∀ t, 0 < f t → 0 < b t)
    (hd : Detailed (grad γ b) g) :
    ∀ᵐ p : Phase, ∀ᵐ σ ∂angular, 0 < f (inner ℝ (dirVec p) σ.val) →
      g p.1 * g p.2 = g (left p.1 p.2 σ) * g (right p.1 p.2 σ) := by
  refine joint_angle ?_ ?_
  · have he {X : Type} [MeasurableSpace X] {A B : X → Prop}
        (ha : MeasurableSet {x | A x}) (hb : MeasurableSet {x | B x}) :
        MeasurableSet {x | A x → B x} := by
      simp only [imp_iff_not_or]
      exact ha.compl.union hb
    refine he (measurableSet_lt measurable_const ?_) (measurableSet_eq_fun ?_ ?_)
    · refine hf.comp ?_
      unfold dirVec
      fun_prop
    · exact (hm.comp (measurable_fst.comp measurable_fst)).mul
        (hm.comp (measurable_snd.comp measurable_fst))
    · refine (hm.comp ?_).mul (hm.comp ?_)
      · unfold left
        fun_prop
      · unfold right
        fun_prop
  · filter_upwards [hd] with x hx
    filter_upwards [hx,show ∀ᵐ y : V, y ≠ x by simp [ae_iff]] with y hy hne
    filter_upwards [hy] with σ hσ
    intro h
    apply hσ
    have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    apply mul_pos (Real.rpow_pos_of_pos hn γ)
    apply hl
    simpa [dirVec, real_inner_smul_left, div_eq_mul_inv, mul_comm] using h

theorem turn_sum (R : Rotation) (p : Phase) :
    (rotatePair R p).1 + (rotatePair R p).2 = p.1 + p.2 := by
  simp only [rotatePair]
  module

theorem turn_diff (R : Rotation) (p : Phase) :
    (rotatePair R p).1 - (rotatePair R p).2 = R (p.1 - p.2) := by
  simp only [rotatePair]
  module

theorem balance_small_turn {γ : ℝ} {b : ℝ → ℝ} {g : Gas}
    (hb : AngularCutoff b) (hm : Measurable g) (hd : Detailed (grad γ b) g) :
    ∃ δ, 0 < δ ∧ ∀ R, smallTurn δ R → equalWeights g R := by
  obtain ⟨f,δ,hf,hl,hδ,ho⟩ := angle_overlap hb
  have he := active_pairs hm hf hl hd
  refine ⟨δ,hδ,?_⟩
  intro R hR
  filter_upwards [he,(rotate_preserve R).1.quasiMeasurePreserving.ae he] with p hp hp'
  by_cases hn : p.1 = p.2
  · have hz : rotatePair R p = p := by
      have heq : (2:ℝ)⁻¹ • (p.2 + p.2) = p.2 := by module
      apply Prod.ext <;> simp [rotatePair,hn,heq]
    rw [hz]
  have hu : ‖dirVec p‖ = 1 := by
    simp only [dirVec,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  have hr : dirVec (rotatePair R p) = R (dirVec p) := by
    simp only [dirVec,turn_diff,LinearIsometryEquiv.norm_map,map_smul]
  have hv : ‖dirVec (rotatePair R p)‖ = 1 := by rw [hr,R.norm_map,hu]
  have hdist : ‖dirVec (rotatePair R p) - dirVec p‖ < δ := by
    rw [hr]
    exact hR _ hu
  obtain ⟨σ,⟨h₁,h₂⟩,h₃,h₄⟩ := ((ho _ _ hv hu hdist).and_eventually (hp'.and hp)).exists
  refine (h₃ h₁).trans (Eq.trans ?_ (h₄ h₂).symm)
  simp only [left,right,turn_sum,turn_diff,LinearIsometryEquiv.norm_map]

end Matter
end

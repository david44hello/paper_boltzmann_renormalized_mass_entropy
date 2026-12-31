-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def oppositeDir (σ : Direction) : Direction :=
  ⟨-σ.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using σ.property⟩

private lemma lintegral_oppositeDir (f : Direction → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ σ, f (oppositeDir σ) ∂angular) = ∫⁻ σ, f σ ∂angular := by
  let R : V ≃ₗᵢ[ℝ] V :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := by intro x y; simp [neg_add_rev, add_comm]
      map_smul' := by intro c x; simp [smul_neg]
      norm_map' := fun x => norm_neg x }
  have hR : MeasurePreserving oppositeDir Exchange.sphereArea Exchange.sphereArea :=
    Exchange.sphereArea_isometry_invariant R
  have harea :
      (∫⁻ σ, f (oppositeDir σ) ∂Exchange.sphereArea) =
        ∫⁻ σ, f σ ∂Exchange.sphereArea := by
    rw [← lintegral_map hf hR.measurable, hR.map_eq]
  change (∫⁻ σ, f (oppositeDir σ)
      ∂((Exchange.sphereArea univ)⁻¹ • Exchange.sphereArea)) =
    ∫⁻ σ, f σ ∂((Exchange.sphereArea univ)⁻¹ • Exchange.sphereArea)
  rw [lintegral_smul_measure, lintegral_smul_measure, harea]

theorem grad_oppositeDir (γ : ℝ) (b : ℝ → ℝ) (v w : V) (σ : Direction) :
    grad γ b w v (oppositeDir σ) = grad γ b v w σ := by
  have hd : inner ℝ (w - v) (oppositeDir σ).val = inner ℝ (v - w) σ.val := by
    change inner ℝ (w - v) (-σ.val) = _
    rw [← neg_sub v w, inner_neg_left, inner_neg_right, neg_neg]
  unfold grad
  rw [hd, norm_sub_rev w v]

private lemma valuesAt_oppositeDir (g : Gas) (v w : V) (σ : Direction) :
    valuesAt g w v (oppositeDir σ) = flipParticles (valuesAt g v w σ) := by
  have hl : left w v (oppositeDir σ) = right v w σ := by
    unfold left right
    rw [add_comm w v, norm_sub_rev w v]
    change (2 : ℝ)⁻¹ • (v + w + ‖v - w‖ • (-σ.val)) = _
    rw [smul_neg, ← sub_eq_add_neg]
  have hr : right w v (oppositeDir σ) = left v w σ := by
    unfold right left
    rw [add_comm w v, norm_sub_rev w v]
    change (2 : ℝ)⁻¹ • (v + w - ‖v - w‖ • (-σ.val)) = _
    rw [smul_neg, sub_neg_eq_add]
  change ((g w, g v), (g (left w v (oppositeDir σ)), g (right w v (oppositeDir σ)))) =
    ((g w, g v), (g (right v w σ), g (left v w σ)))
  rw [hl, hr]

private lemma pairSwap_measurable_valuesAt (g : Gas) (hg : Measurable g) :
    Measurable (fun p : (V × V) × Direction => valuesAt g p.1.1 p.1.2 p.2) := by
  have hv : Measurable (fun p : (V × V) × Direction => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hw : Measurable (fun p : (V × V) × Direction => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hl : Continuous (fun p : (V × V) × Direction => left p.1.1 p.1.2 p.2) := by
    unfold left
    fun_prop
  have hr : Continuous (fun p : (V × V) × Direction => right p.1.1 p.1.2 p.2) := by
    unfold right
    fun_prop
  exact ((hg.comp hv).prodMk (hg.comp hw)).prodMk
    ((hg.comp hl.measurable).prodMk (hg.comp hr.measurable))

set_option maxHeartbeats 600000 in
theorem pairSwap_measurable_grad (γ : ℝ) (b : ℝ → ℝ) (hb : Measurable b) :
    Measurable (fun p : (V × V) × Direction => grad γ b p.1.1 p.1.2 p.2) := by
  have hn : Continuous (fun p : (V × V) × Direction => ‖p.1.1 - p.1.2‖) := by
    fun_prop
  have hi : Continuous (fun p : (V × V) × Direction =>
      inner ℝ (p.1.1 - p.1.2) p.2.val) := by
    fun_prop
  have hp : Measurable (fun p : (V × V) × Direction => ‖p.1.1 - p.1.2‖ ^ γ) := by
    fun_prop
  exact hp.mul (hb.comp (hi.measurable.div hn.measurable))

set_option maxHeartbeats 600000 in
theorem pairSwap_lintegral (F : V → V → Direction → ℝ≥0∞)
    (hF : Measurable (fun p : (V × V) × Direction => F p.1.1 p.1.2 p.2)) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ, F w v (oppositeDir σ) ∂angular) =
      ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ, F v w σ ∂angular := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hFσ (v w : V) : Measurable (F v w) := by
    have hp : Measurable (fun σ : Direction => ((v, w), σ)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using hF.comp hp
  have hI : Measurable (fun p : V × V => ∫⁻ σ, F p.1 p.2 σ ∂angular) := by
    first
    | exact hF.lintegral_prod_right'
    | apply Measurable.lintegral_prod_right
      exact hF
    | exact hF.lintegral_prod_right
  calc
    _ = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ, F w v σ ∂angular := by
      apply lintegral_congr_ae
      filter_upwards with v
      apply lintegral_congr_ae
      filter_upwards with w
      exact lintegral_oppositeDir (F w v) (hFσ w v)
    _ = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ, F v w σ ∂angular := by
      symm
      apply lintegral_lintegral_swap
      exact hI.aemeasurable

set_option maxHeartbeats 600000 in
theorem observe_swap (γ : ℝ) (b : ℝ → ℝ) (g : Gas) (h : Quad → ℝ≥0∞)
    (hb : Measurable b) (hg : Measurable g) (hh : Measurable h) :
    observe (grad γ b) g (h ∘ flipParticles) = observe (grad γ b) g h := by
  let F : V → V → Direction → ℝ≥0∞ :=
    fun v w σ => ENNReal.ofReal (grad γ b v w σ) * h (valuesAt g v w σ)
  have hF : Measurable (fun p : (V × V) × Direction => F p.1.1 p.1.2 p.2) := by
    exact (pairSwap_measurable_grad γ b hb).ennreal_ofReal.mul
      (hh.comp (pairSwap_measurable_valuesAt g hg))
  unfold observe
  refine Eq.trans ?_ (pairSwap_lintegral F hF)
  apply lintegral_congr_ae
  filter_upwards with v
  apply lintegral_congr_ae
  filter_upwards with w
  apply lintegral_congr_ae
  filter_upwards with σ
  change ENNReal.ofReal (grad γ b v w σ) * h (flipParticles (valuesAt g v w σ)) =
    ENNReal.ofReal (grad γ b w v (oppositeDir σ)) *
      h (valuesAt g w v (oppositeDir σ))
  rw [grad_oppositeDir, valuesAt_oppositeDir]

end Matter
end

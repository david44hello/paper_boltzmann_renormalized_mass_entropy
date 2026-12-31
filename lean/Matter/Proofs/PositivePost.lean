-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange
public import Matter.Proofs.GeneralExchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem post_eventual (P : V → Prop) (hg : ∀ᵐ v, P v) :
    ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂angular, P v ∧ P w ∧ P (left v w σ) ∧ P (right v w σ) := by
  classical
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let s : Set V := toMeasurable volume {v : V | ¬ P v}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hnull : (volume : Measure V) {v : V | ¬ P v} = 0 := by
    exact ae_iff.mp hg
  have hs0 : (volume : Measure V) s = 0 := by
    unfold s
    rw [measure_toMeasurable]
    exact hnull
  have havoid : ∀ᵐ v : V, v ∉ s := by
    rw [ae_iff]
    have heq : {v : V | ¬ (v ∉ s)} = s := by
      ext v
      exact not_not
    rw [heq]
    exact hs0
  have hgood (x : V) (hx : x ∉ s) : P x := by
    by_contra h
    exact hx (subset_toMeasurable volume {v : V | ¬ P v} h)
  let bad : Set (V × V) := Prod.fst ⁻¹' s ∪ Prod.snd ⁻¹' s
  have hbad : MeasurableSet bad :=
    (hs.preimage measurable_fst).union (hs.preimage measurable_snd)
  let B : V × V → ℝ≥0∞ := bad.indicator (fun _ => 1)
  have hB : Measurable B := measurable_const.indicator hbad
  have hex := unweighted_exchange (fun v w _ _ => B (v, w))
    (hB.comp measurable_fst)
  have hpre :
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ _σ : Direction, B (v, w) ∂angular) = 0 := by
    calc
      _ = (∫⁻ _v : V, (0 : ℝ≥0∞)) := by
        apply lintegral_congr_ae
        filter_upwards [havoid] with v hv
        calc
          _ = (∫⁻ _w : V, (0 : ℝ≥0∞)) := by
            apply lintegral_congr_ae
            filter_upwards [havoid] with w hw
            have hz : B (v, w) = 0 := by
              simp [B, Set.indicator, bad, hv, hw]
            simp [hz]
          _ = 0 := by simp
      _ = 0 := by simp
  let post : V × V × Direction → V × V := fun p =>
    (left p.1 p.2.1 p.2.2, right p.1 p.2.1 p.2.2)
  have hpost : Continuous post := by
    unfold post left right
    fun_prop
  let H : V × V × Direction → ℝ≥0∞ := fun p => B (post p)
  have hH : Measurable H := hB.comp hpost.measurable
  have hsec (v : V) : Measurable (fun q : V × Direction => H (v, q)) :=
    hH.comp (show Continuous (fun q : V × Direction => (v, q)) by fun_prop).measurable
  have hzero :
      (∫⁻ p, H p ∂(volume : Measure V).prod ((volume : Measure V).prod angular)) = 0 := by
    rw [lintegral_prod H hH.aemeasurable]
    calc
      _ = (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
          B (left v w σ, right v w σ) ∂angular) := by
        apply lintegral_congr_ae
        apply Eventually.of_forall
        intro v
        exact lintegral_prod (fun q : V × Direction => H (v, q))
          (hsec v).aemeasurable
      _ = 0 := hex.symm.trans hpre
  have hae :
      ∀ᵐ p ∂(volume : Measure V).prod ((volume : Measure V).prod angular),
        H p = 0 :=
    (lintegral_eq_zero_iff hH).mp hzero
  filter_upwards [hg, Measure.ae_ae_of_ae_prod hae] with v hv hv'
  filter_upwards [hg, Measure.ae_ae_of_ae_prod hv'] with w hw hw'
  filter_upwards [hw'] with σ hσ
  have hn : ¬ (left v w σ ∈ s ∨ right v w σ ∈ s) := by
    intro h
    have hm : (left v w σ, right v w σ) ∈ bad := h
    change B (left v w σ, right v w σ) = 0 at hσ
    simp [B, Set.indicator, hm] at hσ
  exact ⟨hv, hw, hgood _ (fun h => hn (Or.inl h)), hgood _ (fun h => hn (Or.inr h))⟩

theorem post_nonnegative (g : Gas) (hg : ∀ᵐ v, 0 ≤ g v) :
    ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂angular, 0 ≤ g v * g w ∧
        0 ≤ g (left v w σ) * g (right v w σ) := by
  filter_upwards [post_eventual (fun v => 0 ≤ g v) hg] with v hv
  filter_upwards [hv] with w hw
  filter_upwards [hw] with σ hσ
  exact ⟨mul_nonneg hσ.1 hσ.2.1, mul_nonneg hσ.2.2.1 hσ.2.2.2⟩

end Matter
end

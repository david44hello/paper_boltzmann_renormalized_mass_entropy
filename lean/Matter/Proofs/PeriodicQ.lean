-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.GeneralExchange
public import Matter.Proofs.PositivePost

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem angular_probability : IsProbabilityMeasure angular :=
  Exchange.instIsProbabilityMeasureSphereProb

/-- A measurable set with almost every section conull is conull. -/
private theorem ae_prod_of_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ s) :
    ∀ᵐ z ∂μ.prod ν, z ∈ s := by
  have h0 : (μ.prod ν) sᶜ = 0 := by
    rw [Measure.measure_prod_null hs.compl]
    filter_upwards [h] with x hx
    change ν (Prod.mk x ⁻¹' sᶜ) = 0
    exact ae_iff.mp hx
  exact ae_iff.mpr h0

/-- The points with conull section of a measurable set form a measurable set. -/
private theorem measurableSet_ae_section {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) : MeasurableSet {x : α | ∀ᵐ y ∂ν, (x, y) ∈ s} := by
  have he : {x : α | ∀ᵐ y ∂ν, (x, y) ∈ s} =
      (fun x => ν (Prod.mk x ⁻¹' sᶜ)) ⁻¹' {0} := by
    ext x
    change (∀ᵐ y ∂ν, (x, y) ∈ s) ↔ ν (Prod.mk x ⁻¹' sᶜ) = 0
    exact ae_iff
  rw [he]
  exact (measurableSet_singleton (0 : ℝ≥0∞)).preimage
    (measurable_measure_prodMk_left hs.compl)

/-- Joint version of `post_eventual` for a Borel set of good points. -/
private theorem post_joint {S : Set (V × V)} (hS : MeasurableSet S)
    (h : ∀ᵐ x : V, ∀ᵐ v : V, (x, v) ∈ S) :
    ∀ᵐ p ∂((volume : Measure V).prod (volume : Measure V)),
      ∀ᵐ w : V, ∀ᵐ σ ∂angular,
        (p.1, p.2) ∈ S ∧ (p.1, w) ∈ S ∧
          (p.1, left p.2 w σ) ∈ S ∧ (p.1, right p.2 w σ) ∈ S := by
  haveI : IsProbabilityMeasure angular := angular_probability
  let G : Set ((V × V) × (V × Direction)) :=
    {q | (q.1.1, q.1.2) ∈ S ∧ (q.1.1, q.2.1) ∈ S ∧
      (q.1.1, left q.1.2 q.2.1 q.2.2) ∈ S ∧ (q.1.1, right q.1.2 q.2.1 q.2.2) ∈ S}
  have hG : MeasurableSet G := by
    have cx : Continuous fun q : (V × V) × (V × Direction) => q.1.1 :=
      continuous_fst.comp continuous_fst
    have cv : Continuous fun q : (V × V) × (V × Direction) => q.1.2 :=
      continuous_snd.comp continuous_fst
    have cw : Continuous fun q : (V × V) × (V × Direction) => q.2.1 :=
      continuous_fst.comp continuous_snd
    have cs : Continuous fun q : (V × V) × (V × Direction) => (q.2.2.val : V) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have cl : Continuous fun q : (V × V) × (V × Direction) =>
        left q.1.2 q.2.1 q.2.2 := by
      change Continuous fun q : (V × V) × (V × Direction) =>
        (2:ℝ)⁻¹ • (q.1.2 + q.2.1 + ‖q.1.2 - q.2.1‖ • q.2.2.val)
      exact ((cv.add cw).add ((cv.sub cw).norm.smul cs)).const_smul (2:ℝ)⁻¹
    have cr : Continuous fun q : (V × V) × (V × Direction) =>
        right q.1.2 q.2.1 q.2.2 := by
      change Continuous fun q : (V × V) × (V × Direction) =>
        (2:ℝ)⁻¹ • (q.1.2 + q.2.1 - ‖q.1.2 - q.2.1‖ • q.2.2.val)
      exact ((cv.add cw).sub ((cv.sub cw).norm.smul cs)).const_smul (2:ℝ)⁻¹
    have m1 := hS.preimage (cx.measurable.prodMk cv.measurable)
    have m2 := hS.preimage (cx.measurable.prodMk cw.measurable)
    have m3 := hS.preimage (cx.measurable.prodMk cl.measurable)
    have m4 := hS.preimage (cx.measurable.prodMk cr.measurable)
    exact m1.inter (m2.inter (m3.inter m4))
  have hK : MeasurableSet {p : V × V |
      ∀ᵐ r ∂((volume : Measure V).prod angular), (p, r) ∈ G} :=
    measurableSet_ae_section hG
  have hsec : ∀ᵐ x : V, ∀ᵐ v : V, (x, v) ∈ {p : V × V |
      ∀ᵐ r ∂((volume : Measure V).prod angular), (p, r) ∈ G} := by
    filter_upwards [h] with x hx
    filter_upwards [post_eventual (fun v => (x, v) ∈ S) hx] with v hv
    change ∀ᵐ r ∂((volume : Measure V).prod angular), r ∈ Prod.mk (x, v) ⁻¹' G
    have hm : MeasurableSet (Prod.mk (x, v) ⁻¹' G) := hG.preimage measurable_prodMk_left
    have hv' : ∀ᵐ w : V, ∀ᵐ σ ∂angular, (w, σ) ∈ Prod.mk (x, v) ⁻¹' G := hv
    exact ae_prod_of_sections hm hv'
  have hall := ae_prod_of_sections hK hsec
  filter_upwards [hall] with p hp
  have hp' : ∀ᵐ r ∂((volume : Measure V).prod angular), (p, r) ∈ G := hp
  have hp'' : ∀ᵐ w : V, ∀ᵐ σ ∂angular, (p, (w, σ)) ∈ G :=
    Measure.ae_ae_of_ae_prod hp'
  exact hp''

theorem lifted_Q {d : ℕ} {B : Kernel} {g : State} (h : lifted (.box d) g)
    (a : V) (ha : ∀ i, ∃ z : ℤ, a i = z) :
    ∀ᵐ p : Phase, Q B (slice g (p.1 + a)) p.2 = Q B (slice g p.1) p.2 := by
  have h' : ∀ b : V, (∀ i : Fin 3, i.val < d → ∃ z : ℤ, b i = z) →
      ∀ᵐ p : Phase, g (p.1 + b, p.2) = g p := h
  have hg : ∀ᵐ p : Phase, g (p.1 + a, p.2) = g p := h' a (fun i _ => ha i)
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have good : ∀ p : Phase, p ∈ Nᶜ → g (p.1 + a, p.2) = g p := by
    intro p hp
    by_contra hne
    exact hp (hsub hne)
  have hS : ∀ᵐ p ∂((volume : Measure V).prod (volume : Measure V)), p ∈ Nᶜ :=
    compl_mem_ae_iff.mpr hN0
  have hs : ∀ᵐ x : V, ∀ᵐ v : V, (x, v) ∈ Nᶜ := Measure.ae_ae_of_ae_prod hS
  have key : ∀ᵐ p ∂((volume : Measure V).prod (volume : Measure V)),
      Q B (slice g (p.1 + a)) p.2 = Q B (slice g p.1) p.2 := by
    filter_upwards [post_joint hN.compl hs] with p hp
    have hc : ∀ gain : Bool, collision B (slice g (p.1 + a)) gain p.2 =
        collision B (slice g p.1) gain p.2 := by
      intro gain
      unfold collision
      apply lintegral_congr_ae
      filter_upwards [hp] with w hw
      apply lintegral_congr_ae
      filter_upwards [hw] with σ hσ
      obtain ⟨h1, h2, h3, h4⟩ := hσ
      have e1 : slice g (p.1 + a) p.2 = slice g p.1 p.2 := good (p.1, p.2) h1
      have e2 : slice g (p.1 + a) w = slice g p.1 w := good (p.1, w) h2
      have e3 : slice g (p.1 + a) (left p.2 w σ) = slice g p.1 (left p.2 w σ) :=
        good (p.1, left p.2 w σ) h3
      have e4 : slice g (p.1 + a) (right p.2 w σ) = slice g p.1 (right p.2 w σ) :=
        good (p.1, right p.2 w σ) h4
      simp only [e1, e2, e3, e4]
    unfold Q
    rw [hc true, hc false]
  exact key

end Matter
end

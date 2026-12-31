-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Rates
public import Matter.Proofs.NegativePart
public import Matter.Proofs.SpatialMoments

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem gaussian_integrable :
    Integrable (fun v : V => Real.exp (-‖v‖ ^ 2 / 2)) := by
  have hG : Integrable (fun v : V => Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
    by_contra h
    have hpos : 0 < ∫ v : V, Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
      first
      | rw [GaussianFourier.integral_rexp_neg_mul_sq_norm] <;> positivity
      | simp only [neg_mul]
        rw [GaussianFourier.integral_rexp_neg_mul_sq_norm] <;> positivity
    exact hpos.ne' (integral_undef h)
  refine hG.congr (Eventually.of_forall ?_)
  intro v
  apply congrArg Real.exp
  ring

theorem finite_entropy_slice (point : PointEntropy) {g : Gas} (hi : Integrable g)
    (hn : ∀ᵐ v, 0 ≤ g v) (he : kinetic g) (hd : dissipation hard g ≠ ⊤) :
    finiteEntropy g := by
  have hm : Integrable (fun v => g v * ‖v‖ ^ 2) := by
    unfold kinetic at he
    simpa only [mul_comm] using he
  have hneg : Integrable (fun v => max 0 (-logDensity g v)) :=
    defined_of_moment volume g (fun v => ‖v‖ ^ 2) hi hn
      (Eventually.of_forall fun v => sq_nonneg ‖v‖) hm gaussian_integrable
  have hpos := point g hn hi hd
  unfold finiteEntropy
  refine (hpos.sub hneg).congr (Eventually.of_forall ?_)
  intro v
  change max 0 (logDensity g v) - max 0 (-logDensity g v) = logDensity g v
  rcases le_total 0 (logDensity g v) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem measurable_integral_right {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ y, f (x, y) ∂ν) := by
  first
  | exact hf.lintegral_prod_right'
  | exact hf.lintegral_prod_right

private theorem ae_nested_finite {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (d : X → Y → ℝ≥0∞) (b : X × Y → ℝ≥0∞)
    (hb : Measurable b)
    (hd : (∫⁻ x, ∫⁻ y, d x y ∂ν ∂μ) ≠ ⊤)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, d x y ≠ ⊤ → b (x, y) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, b (x, y) ≠ ⊤ := by
  classical
  let c : X × Y → ℝ≥0∞ := fun p => if b p = ⊤ then ⊤ else 0
  have hc : Measurable c := by
    have hs : MeasurableSet {p | b p = ⊤} :=
      hb (measurableSet_singleton ⊤)
    exact Measurable.ite hs measurable_const measurable_const
  have hle : (∫⁻ x, ∫⁻ y, c (x, y) ∂ν ∂μ) ≤
      ∫⁻ x, ∫⁻ y, d x y ∂ν ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    refine lintegral_mono_ae ?_
    filter_upwards [hx] with y hy
    by_cases hxy : d x y = ⊤
    · rw [hxy]
      exact le_top
    · simp [c, hy hxy]
  have hfin : (∫⁻ x, ∫⁻ y, c (x, y) ∂ν ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hd hle
  have hout : Measurable (fun x => ∫⁻ y, c (x, y) ∂ν) :=
    measurable_integral_right ν hc
  filter_upwards [ae_lt_top hout hfin] with x hx
  have hin : Measurable (fun y => c (x, y)) :=
    hc.comp (measurable_const.prodMk measurable_id)
  filter_upwards [ae_lt_top hin hx.ne] with y hy
  intro heq
  have htop : c (x, y) = ⊤ := by simp [c, heq]
  exact hy.ne htop

private theorem finite_entropy_iff_integral {g k : Gas}
    (hi : Integrable g) (hk : g =ᵐ[volume] k) :
    finiteEntropy g ↔ (∫⁻ v, ‖logDensity k v‖ₑ) ≠ ⊤ := by
  have hki : Integrable k := hi.congr hk
  have hm : AEStronglyMeasurable (logDensity k) volume :=
    (hki.aemeasurable.mul
      (Real.measurable_log.comp_aemeasurable hki.aemeasurable)).aestronglyMeasurable
  have heq : logDensity g =ᵐ[volume] logDensity k := by
    filter_upwards [hk] with v hv
    simp only [logDensity, hv]
  unfold finiteEntropy
  rw [integrable_congr heq]
  constructor
  · intro h
    exact (show (∫⁻ v, ‖logDensity k v‖ₑ) < ⊤ from h.2).ne
  · intro h
    exact ⟨hm, lt_top_iff_ne_top.mpr h⟩

theorem finite_local_from_D (point : PointEntropy) {F : Trajectory} {T : ℝ}
    (sol : Solution circle hard (Icc 0 T) F) (en : EBound circle F (Icc 0 T))
    (hd : totalD circle hard F 0 T ≠ ⊤) : FiniteLocalEntropy F T := by
  obtain ⟨E, hE⟩ := en
  obtain ⟨f, hf, hF⟩ := sol.measurable.aemeasurable
  letI : SFinite (space circle) := by
    change SFinite ((volume : Measure V).restrict cube)
    infer_instance
  let G : ℝ × V → Gas := fun z v => f (z.1, z.2, v)
  let b : ℝ × V → ℝ≥0∞ := fun z => ∫⁻ v, ‖logDensity (G z) v‖ₑ
  have hb : Measurable b := by
    have hm : Measurable (fun z : (ℝ × V) × V => G z.1 z.2) := by
      exact hf.comp (show Measurable
        (fun z : (ℝ × V) × V => (z.1.1, z.1.2, z.2)) by fun_prop)
    have hl : Measurable
        (fun z : (ℝ × V) × V => ‖logDensity (G z.1) z.2‖ₑ) :=
      (hm.mul (Real.measurable_log.comp hm)).enorm
    exact measurable_integral_right (volume : Measure V) hl
  have hrep : ∀ᵐ z ∂(volume.restrict (Icc 0 T)).prod (volume : Measure Phase),
      F z.1 z.2 = f z := by
    have hvol : (volume : Measure Phase) = volume.restrict (univ : Set Phase) :=
      Measure.restrict_univ.symm
    rw [hvol, Measure.prod_restrict]
    exact hF
  have hslices : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space circle,
      slice (F t) x =ᵐ[volume] G (t, x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrep] with t ht
    have hp : ∀ᵐ p ∂(volume : Measure V).prod (volume : Measure V),
        F t p = f (t, p) := ht
    change ∀ᵐ x ∂(volume : Measure V).restrict cube,
      slice (F t) x =ᵐ[volume] G (t, x)
    apply ae_restrict_of_ae
    exact Measure.ae_ae_of_ae_prod hp
  have hlocal : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space circle,
      (finiteEntropy (slice (F t) x) ↔ b (t, x) ≠ ⊤) ∧
      (dissipation hard (slice (F t) x) ≠ ⊤ → finiteEntropy (slice (F t) x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslices] with t ht hslice
    have he : totalEnergy circle (F t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t ht)
    have hden := density_slices (sol.integrable t ht) (sol.nonneg t ht) he
    filter_upwards [hden, hslice] with x hx hxeq
    obtain ⟨hi, hk, hn⟩ := hx
    exact ⟨finite_entropy_iff_integral hi hxeq,
      fun hd' => finite_entropy_slice point hi hn hk hd'⟩
  have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space circle,
      dissipation hard (slice (F t) x) ≠ ⊤ → b (t, x) ≠ ⊤ := by
    filter_upwards [hlocal] with t ht
    filter_upwards [ht] with x hx
    exact fun hd' => hx.1.mp (hx.2 hd')
  have hfinite : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂space circle,
      b (t, x) ≠ ⊤ :=
    ae_nested_finite (μ := volume.restrict (Icc 0 T)) (ν := space circle)
      (fun t x => dissipation hard (slice (F t) x)) b hb hd hbound
  unfold FiniteLocalEntropy
  filter_upwards [hlocal, hfinite] with t ht hft
  filter_upwards [ht, hft] with x hx hfx
  exact hx.1.mpr hfx

end Matter
end

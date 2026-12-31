-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem integrable_rate_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g : α → ℝ} (hw : Integrable w μ)
    (hg : AEMeasurable g μ) (b : ℝ → ℝ) (hb : Measurable b)
    (C : ℝ) (hc : ∀ r, |b r| ≤ C) :
    Integrable (fun x => w x * b (g x)) μ := by
  have hbg : AEMeasurable (fun x => b (g x)) μ :=
    hb.comp_aemeasurable hg
  refine (hw.norm.mul_const C).mono'
    (hw.aestronglyMeasurable.mul hbg.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hc (g x)) (abs_nonneg _)

theorem rate_test_real {Ω : Region} {B : Kernel} {F : Trajectory} {s t : ℝ}
    {ν : Measure Quad} (hν : RateLaw Ω B F s t ν) (gain : Bool)
    (hi : Integrable (productAt gain) ν) (hp : ∀ᵐ p ∂ν, 0 ≤ productAt gain p)
    (hf : AEMeasurable (Function.uncurry F) (timePhase Ω s t))
    (hr : AEMeasurable (eventRate B F gain) (timePhase Ω s t))
    (b : ℝ → ℝ) (hb : Measurable b) (C : ℝ) (hc : ∀ r, |b r| ≤ C) :
    Integrable (fun z => (eventRate B F gain z).toReal * b (F z.1 z.2)) (timePhase Ω s t) ∧
    Integrable (fun p => productAt gain p * b p.1.1) ν ∧
    (∫ p, productAt gain p * b p.1.1 ∂ν) =
      ∫ z, (eventRate B F gain z).toReal * b (F z.1 z.2) ∂timePhase Ω s t := by
  have htotal :
      (∫⁻ p, ENNReal.ofReal (productAt gain p) ∂ν) =
        ∫⁻ z, eventRate B F gain z ∂timePhase Ω s t := by
    simpa only [mul_one] using
      hν gain (fun _ => 1) measurable_const (fun _ => ENNReal.one_ne_top)
  have hfin : (∫⁻ z, eventRate B F gain z ∂timePhase Ω s t) ≠ ⊤ := by
    rw [← htotal, ← ofReal_integral_eq_lintegral_ofReal hi hp]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ z ∂timePhase Ω s t, eventRate B F gain z < ⊤ := by
    have hmk : ∀ᵐ z ∂timePhase Ω s t, hr.mk (eventRate B F gain) z < ⊤ := by
      apply ae_lt_top hr.measurable_mk
      rw [← lintegral_congr_ae hr.ae_eq_mk]
      simpa only [lt_top_iff_ne_top] using hfin
    filter_upwards [hr.ae_eq_mk, hmk] with z he hz
    exact lt_of_eq_of_lt he hz
  have hrate :
      Integrable (fun z => (eventRate B F gain z).toReal) (timePhase Ω s t) :=
    integrable_toReal_of_lintegral_ne_top hr hfin
  have hright :
      Integrable (fun z => (eventRate B F gain z).toReal * b (F z.1 z.2))
        (timePhase Ω s t) :=
    integrable_rate_mul hrate hf b hb C hc
  have hproj : AEMeasurable (fun p : Quad => p.1.1) ν :=
    (measurable_fst.comp measurable_fst).aemeasurable
  have hleft : Integrable (fun p => productAt gain p * b p.1.1) ν :=
    integrable_rate_mul hi hproj b hb C hc
  refine ⟨hright, hleft, ?_⟩
  have hpart (a : ℝ → ℝ) (ha : Measurable a) :
      (∫⁻ p, ENNReal.ofReal (productAt gain p * a p.1.1) ∂ν) =
        ∫⁻ z, ENNReal.ofReal ((eventRate B F gain z).toReal * a (F z.1 z.2))
          ∂timePhase Ω s t := by
    calc
      (∫⁻ p, ENNReal.ofReal (productAt gain p * a p.1.1) ∂ν) =
          ∫⁻ p, ENNReal.ofReal (productAt gain p) * ENNReal.ofReal (a p.1.1) ∂ν := by
            apply lintegral_congr_ae
            filter_upwards [hp] with p h
            exact ENNReal.ofReal_mul h
      _ = ∫⁻ z, eventRate B F gain z * ENNReal.ofReal (a (F z.1 z.2))
          ∂timePhase Ω s t :=
            hν gain (fun r => ENNReal.ofReal (a r)) ha.ennreal_ofReal
              (fun _ => ENNReal.ofReal_ne_top)
      _ = ∫⁻ z, ENNReal.ofReal ((eventRate B F gain z).toReal * a (F z.1 z.2))
          ∂timePhase Ω s t := by
            apply lintegral_congr_ae
            filter_upwards [hae] with z hz
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
  have hpos := hpart b hb
  have hneg := hpart (fun r => -b r) hb.neg
  simp only [mul_neg] at hneg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hleft,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hright, hpos, hneg]

end Matter
end

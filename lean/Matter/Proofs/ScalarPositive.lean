-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ScalarFlight

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b c x : ℝ} {r p l : ℝ → ℝ}

lemma Moving.lower (h : Moving a b c r p l) (hf : Forward c a b)
    (hp : 0 ≤ᵐ[volume.restrict (uIcc a b)] p) :
    l a * Real.exp (-(pathMass r b a / |c|)) ≤ l b := by
  rw [h.formula hf]
  refine le_add_of_nonneg_right (integral_nonneg_of_ae ?_)
  filter_upwards [hp] with y hy
  exact mul_nonneg hy (by positivity)

lemma Moving.nonneg (h : Moving a b c r p l) (hf : Forward c a b)
    (hp : 0 ≤ᵐ[volume.restrict (uIcc a b)] p) (ha : 0 ≤ l a) (hx : x ∈ uIcc a b) :
    0 ≤ l x := by
  have hs := uIcc_subset_uIcc_left hx
  exact (mul_nonneg ha (Real.exp_pos _).le).trans
    ((h.restrict hs).lower (hf.left hx)
      (hp.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))))

lemma Moving.enn_formula (h : Moving a b c r p l) (hf : Forward c a b)
    (hr : Measurable r) (hn : ∀ z, 0 ≤ r z)
    (hp : 0 ≤ᵐ[volume.restrict (uIcc a b)] p) (ha : 0 ≤ l a) :
    ENNReal.ofReal (l b) = ENNReal.ofReal (l a) *
      ENNReal.ofReal (Real.exp (-(pathMass r b a / |c|))) +
      ∫⁻ y in uIcc a b, ENNReal.ofReal (p y) *
        ENNReal.ofReal (Real.exp (-(pathMass r b y / |c|)) / |c|) := by
  let D := fun y => Real.exp (-(pathMass r b y / |c|)) / |c|
  have hD : Measurable D := by
    have hm := (pathMass_meas hr).comp (show Measurable (fun y : ℝ => (b,y)) by fun_prop)
    simp only [Function.comp_def] at hm
    exact (hm.div_const _).neg.exp.div_const _
  have hi := (intervalIntegrable_iff').mp h.gain
  have hgn : 0 ≤ᵐ[volume.restrict (uIcc a b)] (fun y => p y * D y) := by
    filter_upwards [hp] with y hy
    exact mul_nonneg hy (by unfold D; positivity)
  have hg : IntegrableOn (fun y => p y * D y) (uIcc a b) := by
    refine (hi.div_const |c|).mono' (hi.aestronglyMeasurable.mul hD.aestronglyMeasurable) ?_
    filter_upwards [hp,hgn] with y hy hz
    change 0 ≤ p y at hy
    change 0 ≤ p y * D y at hz
    change ‖p y * D y‖ ≤ p y / |c|
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    unfold D
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hy
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (pathMass_nonneg hn _ _) (abs_nonneg _))))) (abs_nonneg _)
  rw [h.formula hf, ENNReal.ofReal_add (by positivity) (integral_nonneg_of_ae hgn),
    ENNReal.ofReal_mul ha, ofReal_integral_eq_lintegral_ofReal hg hgn]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hp] with y hy
  exact ENNReal.ofReal_mul hy

lemma Moving.enn_balance (h : Moving a b c r p l) (hf : Forward c a b)
    (hn : ∀ z, 0 ≤ r z) (hp : 0 ≤ᵐ[volume.restrict (uIcc a b)] p) (ha : 0 ≤ l a) :
    ENNReal.ofReal |c| * ENNReal.ofReal (l b) +
      (∫⁻ z in uIcc a b, ENNReal.ofReal (r z) * ENNReal.ofReal (l z)) =
    ENNReal.ofReal |c| * ENNReal.ofReal (l a) +
      ∫⁻ z in uIcc a b, ENNReal.ofReal (p z) := by
  have hb := h.nonneg hf hp ha (right_mem_uIcc (a := a) (b := b))
  have hl : 0 ≤ᵐ[volume.restrict (uIcc a b)] fun z => r z * l z := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with z hz
    exact mul_nonneg (hn z) (h.nonneg hf hp ha hz)
  have hi := (intervalIntegrable_iff').mp (h.rate.mul_continuousOn h.regular.continuousOn)
  have he := congrArg ENNReal.ofReal (h.balance hf)
  rw [ENNReal.ofReal_add (by positivity) (integral_nonneg_of_ae hl),
      ENNReal.ofReal_add (by positivity) (integral_nonneg_of_ae hp),
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hi hl,
      ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff').mp h.gain) hp] at he
  simp_rw [ENNReal.ofReal_mul (hn _)] at he
  exact he

lemma Moving.sub {q g : ℝ → ℝ} (h : Moving a b c r p l) (k : Moving a b c r q g) :
    Moving a b c r (fun x => p x - q x) (fun x => l x - g x) := by
  refine ⟨h.rate,h.gain.sub k.gain,h.regular.sub k.regular,?_⟩
  filter_upwards [h.ode,k.ode] with z hz gz
  convert hz.sub gz using 1
  ring

end Slab

end Matter
end

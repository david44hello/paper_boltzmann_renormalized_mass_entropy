-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem approximate_angle {b : ℝ → ℝ} (hb : AngularCutoff b) :
    ∃ (f : ℝ → ℝ) (A : ℝ), Measurable f ∧ (∀ t, 0 ≤ f t) ∧
      (∀ t, 0 < f t → 0 < b t) ∧ 0 < A ∧
      IntegrableOn f (Ioo (-1:ℝ) 1) ∧
      (∫ t in Ioo (-1:ℝ) 1, f t) = A ∧
      ∃ g : ℝ → ℝ, Continuous g ∧ (∫ t in Ioo (-1:ℝ) 1, |f t - g t|) < A/4 := by
  let μ := (volume : Measure ℝ).restrict (Ioo (-1) 1)
  have hi : Integrable b μ := hb.2.1.mono_set Ioo_subset_Icc_self
  let hm := hi.aemeasurable
  let N := toMeasurable μ {t | b t ≠ hm.mk b t}
  have hN : μ N = 0 := by
    exact (measure_toMeasurable (μ := μ) _).trans (ae_iff.mp hm.ae_eq_mk)
  have hN' : MeasurableSet N := measurableSet_toMeasurable _ _
  let f : ℝ → ℝ := Nᶜ.indicator (fun t => max (hm.mk b t) 0)
  have hf : Measurable f :=
    (hm.measurable_mk.max measurable_const).indicator hN'.compl
  have hgood (x : ℝ) (h : x ∉ N) : b x = hm.mk b x :=
    by by_contra hn; exact h (subset_toMeasurable μ _ hn)
  have heq : f =ᵐ[μ] b := by
    have h₁ : ∀ᵐ x ∂μ, x ∉ N := by rw [ae_iff]; simpa using hN
    filter_upwards [h₁,ae_restrict_mem measurableSet_Ioo] with x hx hx'
    have hp := hb.1 x (Ioo_subset_Icc_self hx')
    simpa [f,hx,← hgood x hx,max_eq_left hp]
  have hfi := hi.congr heq.symm
  have hpos : 0 < ∫ t, f t ∂μ := by
    rw [integral_congr_ae heq]
    have h := hb.2.2
    rw [integral_Icc_eq_integral_Ioo] at h
    exact h
  obtain ⟨g,_,hgc,hg,_⟩ := hfi.exists_hasCompactSupport_integral_sub_le
    (show 0 < (∫ t, f t ∂μ)/8 from by positivity)
  refine ⟨f,_,hf,?_,?_,hpos,hfi,rfl,g,hg,?_⟩
  · intro t
    by_cases hn : t ∈ N <;> simp [f,hn]
  · intro t ht
    by_cases hn : t ∈ N
    · simp [f,hn] at ht
    · simpa [f,hn,← hgood t hn] using ht
  · simp only [Real.norm_eq_abs] at hgc
    exact hgc.trans_lt (by linarith)
end Matter
end

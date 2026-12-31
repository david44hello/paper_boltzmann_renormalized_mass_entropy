-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem window_norm_le_one {χ : Gas} {r : ℝ} (hc : Window χ r) (v : V) :
    ‖χ v‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hc.range v).1]
  exact (hc.range v).2

private theorem integral_indicator_one_eq_real (μ : Measure V) {s : Set V}
    (hs : MeasurableSet s) :
    (∫ v, s.indicator (fun _ : V => (1 : ℝ)) v ∂μ) = μ.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

theorem window_limit (μ : Measure V) (hf : μ univ ≠ ⊤)
    (χ : ℝ → Gas) (hc : ∀ r ∈ Ioc 0 1, Window (χ r) r) :
    Tendsto (fun r => ∫ v, χ r v ∂μ) (𝓝[>] 0) (𝓝 (μ.real {0})) := by
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hf⟩
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, r < a :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  have hw : ∀ᶠ r : ℝ in 𝓝[>] 0, Window (χ r) r := by
    filter_upwards [hpos, hsmall 1 zero_lt_one] with r hr hr'
    exact hc r ⟨hr, hr'.le⟩
  rw [← integral_indicator_one_eq_real μ (measurableSet_singleton (0 : V))]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : V => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hw] with r h
    exact h.regular.2.1.continuous.aestronglyMeasurable
  · filter_upwards [hw] with r h
    exact ae_of_all μ (fun v => window_norm_le_one h v)
  · refine ae_of_all μ fun v => ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hv : v = 0
    · subst v
      filter_upwards [hw, hpos] with r h hr
      have he : χ r 0 = 1 := h.inner 0 (by simpa using hr.le)
      simp [Set.indicator, he]
    · filter_upwards [hw, hsmall (‖v‖ / 2) (half_pos (norm_pos_iff.mpr hv))]
        with r h hr
      have he : χ r v = 0 := h.outer v (by linarith)
      simp [Set.indicator, hv, he]

theorem shell_bound (μ : Measure V) (hf : μ univ ≠ ⊤) {χ : Gas} {r : ℝ}
    (hr : 0 < r) (hc : Window χ r) :
    μ.real {v : V | v ≠ 0 ∧ ‖v‖ ≤ r} + μ.real {0} ≤ ∫ v, χ v ∂μ := by
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hf⟩
  let s : Set V := {v : V | v ≠ 0 ∧ ‖v‖ ≤ r}
  have h0 : MeasurableSet ({0} : Set V) := measurableSet_singleton _
  have hs : MeasurableSet s := by
    change MeasurableSet (({0} : Set V)ᶜ ∩ {v : V | ‖v‖ ≤ r})
    exact h0.compl.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have h1 : Integrable (fun _ : V => (1 : ℝ)) μ := integrable_const _
  have hχ : Integrable χ μ :=
    h1.mono' hc.regular.2.1.continuous.aestronglyMeasurable
      (ae_of_all μ (fun v => window_norm_le_one hc v))
  change μ.real s + μ.real {0} ≤ ∫ v, χ v ∂μ
  rw [← integral_indicator_one_eq_real μ hs,
      ← integral_indicator_one_eq_real μ h0,
      ← integral_add (h1.indicator hs) (h1.indicator h0)]
  apply integral_mono ((h1.indicator hs).add (h1.indicator h0)) hχ
  intro v
  by_cases hv : v = 0
  · subst v
    have he : χ 0 = 1 := hc.inner 0 (by simpa using hr.le)
    simp [s, Set.indicator, he]
  · by_cases hvr : ‖v‖ ≤ r
    · simp [s, Set.indicator, hv, hvr, hc.inner v hvr]
    · simpa [s, Set.indicator, hv, hvr] using (hc.range v).1

end Matter
end

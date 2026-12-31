-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma integral_le_bound_mul {μ : Measure V} [IsFiniteMeasure μ]
    {f : V → ℝ} {b m : ℝ} (hm : μ.real univ ≤ m) (hb : 0 ≤ b)
    (hf : ∀ v, f v ≤ b) :
    (∫ v, f v ∂μ) ≤ b * m := by
  calc
    _ ≤ μ.real univ * b := by
      by_cases hi : Integrable f μ
      · calc
          _ ≤ ∫ _ : V, b ∂μ := integral_mono hi (integrable_const b) hf
          _ = _ := by rw [integral_const, smul_eq_mul]
      · rw [integral_undef hi]
        exact mul_nonneg ENNReal.toReal_nonneg hb
    _ = b * μ.real univ := mul_comm _ _
    _ ≤ b * m := mul_le_mul_of_nonneg_left hm hb

theorem window_rate_bound {A : ℝ → ℝ} {r C m : ℝ} {χ : Gas} {μ : Measure V}
    (hm : μ univ ≠ ⊤) (hb : μ.real univ ≤ m) (hc : 0 ≤ C) (ha : 0 ≤ A r)
    (h : ∀ v w, kernelTest A χ v w ≤ C * (A r + r^2)) :
    weakRate A χ μ ≤ C * (A r + r^2) * m^2 := by
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hm⟩
  have hm0 : 0 ≤ m := le_trans ENNReal.toReal_nonneg hb
  have hk0 : 0 ≤ C * (A r + r^2) :=
    mul_nonneg hc (add_nonneg ha (sq_nonneg r))
  unfold weakRate
  calc
    _ ≤ C * (A r + r^2) * m * m := by
      refine integral_le_bound_mul hb (mul_nonneg hk0 hm0) ?_
      intro v
      exact integral_le_bound_mul hb hk0 (h v)
    _ = _ := by ring

theorem window_change {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    {r C m : ℝ} {χ : Gas} (hr : 0 < r) (win : Window χ r)
    (hm : ∀ x ∈ Icc 0 t, (μ x).real univ ≤ m) (hc : 0 ≤ C) (ha : 0 ≤ A r)
    (hk : ∀ v w, kernelTest A χ v w ≤ C * (A r + r^2)) :
    (∫ v, χ v ∂μ t) ≤ (∫ v, χ v ∂μ s) + J t - J s +
      (1/2:ℝ) * (t-s) * (C * (A r + r^2) * m^2) := by
  obtain ⟨his, hbs⟩ := h.balance χ win.regular s hs
  obtain ⟨hit, hbt⟩ := h.balance χ win.regular t (hs.trans ht)
  have hz : χ 0 = 1 := win.inner 0 (by simpa using hr.le)
  have hsub : Ioc s t ⊆ Icc 0 t := by
    intro x hx
    exact ⟨hs.trans hx.1.le, hx.2⟩
  have hi := hit.mono_set hsub
  have hd : Disjoint (Icc 0 s) (Ioc s t) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have hu : Icc 0 s ∪ Ioc s t = Icc 0 t := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro (⟨hx, hxs⟩ | ⟨hsx, hx⟩)
      · exact ⟨hx, hxs.trans ht⟩
      · exact ⟨hs.trans hsx.le, hx⟩
    · rintro ⟨hx, hxt⟩
      rcases le_or_gt x s with hxs | hsx
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr ⟨hsx, hxt⟩
  have hadd := setIntegral_union hd measurableSet_Ioc his hi
  rw [hu] at hadd
  have hbound :
      (∫ x in Ioc s t, weakRate A χ (μ x)) ≤
        (t-s) * (C * (A r + r^2) * m^2) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc s t)) := by
      constructor
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    calc
      _ ≤ ∫ _x in Ioc s t, C * (A r + r^2) * m^2 := by
        refine integral_mono_ae hi (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact window_rate_bound (h.finite x (hsub hx).1)
          (hm x (hsub hx)) hc ha hk
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  rw [hbt, hbs, hz, hadd, mul_assoc (1/2:ℝ) (t-s)]
  have hhalf := mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 1/2)
  linarith only [hhalf]

end Matter
end

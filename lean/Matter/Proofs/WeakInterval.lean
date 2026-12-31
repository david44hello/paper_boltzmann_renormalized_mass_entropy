-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.WeakEstimate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem weak_interval_lower {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    {r : ℝ} {χ : Gas} (hr : 0 < r) (hw : Window χ r) :
    IntegrableOn (fun x => weakRate A χ (μ x)) (Icc s t) ∧
    -2 * ((μ s).real univ + J t - J s) ≤ ∫ x in Icc s t, weakRate A χ (μ x) := by
  obtain ⟨his, hbs⟩ := h.balance χ hw.regular s hs
  obtain ⟨hit, hbt⟩ := h.balance χ hw.regular t (hs.trans ht)
  have hi : IntegrableOn (fun x => weakRate A χ (μ x)) (Icc s t) :=
    hit.mono_set (Icc_subset_Icc hs le_rfl)
  refine ⟨hi, ?_⟩
  have hio : IntegrableOn (fun x => weakRate A χ (μ x)) (Ioc s t) :=
    hi.mono_set Ioc_subset_Icc_self
  have hd : Disjoint (Icc (0 : ℝ) s) (Ioc s t) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  have hu : Icc (0 : ℝ) s ∪ Ioc s t = Icc 0 t := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro (⟨hx, hxs⟩ | ⟨hsx, hxt⟩)
      · exact ⟨hx, hxs.trans ht⟩
      · exact ⟨hs.trans hsx.le, hxt⟩
    · rintro ⟨hx, hxt⟩
      rcases le_or_gt x s with hxs | hsx
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr ⟨hsx, hxt⟩
  have hsplit := setIntegral_union hd measurableSet_Ioc his hio
  rw [hu, ← integral_Icc_eq_integral_Ioc] at hsplit
  have hw0 : χ 0 = 1 := hw.inner 0 (by simpa using hr.le)
  rw [hw0, one_mul] at hbs hbt
  rw [hsplit] at hbt
  have hlower : 0 ≤ ∫ v, χ v ∂μ t :=
    integral_nonneg fun v => (hw.range v).1
  letI : IsFiniteMeasure (μ s) :=
    ⟨lt_top_iff_ne_top.mpr (h.finite s hs)⟩
  have hupper : (∫ v, χ v ∂μ s) ≤ (μ s).real univ := by
    by_cases hχ : Integrable χ (μ s)
    · calc
        (∫ v, χ v ∂μ s) ≤ ∫ _ : V, (1 : ℝ) ∂μ s :=
          integral_mono hχ (integrable_const _) (fun v => (hw.range v).2)
        _ = (μ s).real univ := by
          rw [integral_const, smul_eq_mul, mul_one]
    · rw [integral_undef hχ]
      exact ENNReal.toReal_nonneg
  linarith only [hbs, hbt, hlower, hupper]

end Matter
end

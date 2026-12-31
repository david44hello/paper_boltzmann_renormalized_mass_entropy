-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.FatouReal

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace NNReal

private lemma ofReal_add_liminf (u : ℕ → ℝ) (d : ℝ≥0∞) (a : ℝ)
    (ha : 0 ≤ a)
    (hu : Tendsto (fun n => (u n : EReal)) atTop (𝓝 (d : EReal))) :
    d ≤ liminf (fun n => ENNReal.ofReal (u n + a)) atTop := by
  by_contra! h
  obtain ⟨r, hr, hrd⟩ := exists_between h
  have hrd' : (r : EReal) < (d : EReal) := by
    exact_mod_cast hrd
  lift r to ℝ≥0 using (ne_of_lt (lt_of_lt_of_le hrd le_top))
  have hbound : (fun _ : ℕ => (r : ℝ≥0∞)) ≤ᶠ[atTop]
      (fun n => ENNReal.ofReal (u n + a)) := by
    filter_upwards [hu.eventually (eventually_gt_nhds hrd')] with n hn
    change ((r : ℝ) : EReal) < (u n : EReal) at hn
    have hru : (r : ℝ) < u n := by exact_mod_cast hn
    calc
      (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by simp
      _ ≤ ENNReal.ofReal (u n + a) :=
        ENNReal.ofReal_le_ofReal (hru.le.trans (le_add_of_nonneg_right ha))
  apply hr.not_ge
  calc
    (r : ℝ≥0∞) = liminf (fun _ : ℕ => (r : ℝ≥0∞)) atTop := by simp
    _ ≤ _ := liminf_le_liminf hbound

theorem diverge_sym {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (D : X → ℝ≥0∞) (H : X → ℝ)
    (hi : ∀ n, Integrable (f n) μ) (hH : Integrable H μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ H x) (hlo : ∀ n, ∀ᵐ x ∂μ, -H x ≤ f n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (f n x : EReal)) atTop (𝓝 (D x : EReal)))
    (htop : (∫⁻ x, D x ∂μ) = ⊤) :
    Tendsto (fun n => (↑(∫ x, f n x ∂μ) : EReal)) atTop (𝓝 ⊤) := by
  have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (f n x + H x)) μ :=
    fun n => ((hi n).aemeasurable.add hH.aemeasurable).ennreal_ofReal
  have hinf :
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x + H x) ∂μ) atTop = ⊤ := by
    apply top_unique
    calc
      ⊤ = ∫⁻ x, D x ∂μ := htop.symm
      _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x + H x)) atTop ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hp, hlim] with x hx hxlim
        exact ofReal_add_liminf (fun n => f n x) (D x) (H x) hx hxlim
      _ ≤ _ := lintegral_liminf_le' hm
  have hid (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f n x + H x) ∂μ) =
        ENNReal.ofReal ((∫ x, f n x ∂μ) + ∫ x, H x ∂μ) := by
    have hnn : ∀ᵐ x ∂μ, 0 ≤ f n x + H x := by
      filter_upwards [hlo n] with x hx
      linarith
    rw [← integral_add (hi n) hH]
    exact (ofReal_integral_eq_lintegral_ofReal ((hi n).add hH) hnn).symm
  simp_rw [hid] at hinf
  rw [EReal.tendsto_coe_nhds_top_iff]
  refine tendsto_atTop.2 fun b => ?_
  have hlt : ENNReal.ofReal (b + ∫ x, H x ∂μ) <
      liminf (fun n => ENNReal.ofReal ((∫ x, f n x ∂μ) + ∫ x, H x ∂μ)) atTop := by
    rw [hinf]
    exact ENNReal.ofReal_lt_top
  filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
  exact le_of_not_gt fun h =>
    hn.not_ge (ENNReal.ofReal_le_ofReal (add_le_add h.le le_rfl))

end Matter
end

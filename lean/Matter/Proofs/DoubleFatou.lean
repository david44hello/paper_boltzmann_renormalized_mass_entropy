-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem fatou_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : ℕ → α → ℝ} {H : α → ℝ≥0∞} {B : ℕ → ℝ}
    (hi : ∀ n, Integrable (u n) ν)
    (hn : ∀ n, 0 ≤ᵐ[ν] u n)
    (hb : ∀ n, (∫ a, u n a ∂ν) ≤ B n)
    (hl : ∀ᵐ a ∂ν, H a ≤ liminf (fun n => ENNReal.ofReal (u n a)) atTop) :
    (∫⁻ a, H a ∂ν) ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
  let U : ℕ → α → ℝ≥0∞ := fun n a => ENNReal.ofReal (u n a)
  have hU : ∀ n, AEMeasurable (U n) ν :=
    fun n => (hi n).aemeasurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ a, liminf (fun n => U n a) atTop ∂ν :=
      lintegral_mono_ae hl
    _ ≤ liminf (fun n => ∫⁻ a, U n a ∂ν) atTop := by
      apply lintegral_liminf_le'
      exact hU
    _ ≤ _ := by
      refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      calc
        (∫⁻ a, U n a ∂ν) = ENNReal.ofReal (∫ a, u n a ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)).symm
        _ ≤ ENNReal.ofReal (B n) := ENNReal.ofReal_le_ofReal (hb n)

theorem double_fatou {μ : ℝ → Measure V} {s t : ℝ} {F : V → ℝ≥0∞}
    (f : ℕ → Gas) (g : ℕ → ℝ → ℝ) (M : ℝ)
    (hf : ∀ n x, x ∈ Icc s t → Integrable (f n) (μ x))
    (hp : ∀ n w, 0 ≤ f n w)
    (hl : ∀ w, ∀ᶠ n in atTop, F w ≤ ENNReal.ofReal (f n w))
    (hfg : ∀ n x, x ∈ Icc s t → (∫ w, f n w ∂μ x) ≤ g n x)
    (hg : ∀ n, IntegrableOn (g n) (Icc s t))
    (hM : ∀ n, (∫ x in Icc s t, g n x) ≤ M) :
    (∫⁻ x in Icc s t, ∫⁻ w, F w ∂μ x) ≤ ENNReal.ofReal M := by
  have hgn : ∀ n, 0 ≤ᵐ[volume.restrict (Icc s t)] g n := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact le_trans (integral_nonneg (hp n)) (hfg n x hx)
  have hinner (x : ℝ) (hx : x ∈ Icc s t) :
      (∫⁻ w, F w ∂μ x) ≤ liminf (fun n => ENNReal.ofReal (g n x)) atTop := by
    refine fatou_bound (ν := μ x) (u := f) (H := F) (B := fun n => g n x)
      (fun n => hf n x hx) (fun n => Eventually.of_forall (hp n))
      (fun n => hfg n x hx) ?_
    refine Eventually.of_forall fun w => ?_
    calc
      F w = liminf (fun _ : ℕ => F w) atTop := by simp
      _ ≤ _ := liminf_le_liminf (hl w)
  calc
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal M) atTop := by
      refine fatou_bound (ν := volume.restrict (Icc s t)) (u := g)
        (H := fun x => ∫⁻ w, F w ∂μ x) (B := fun _ => M)
        (fun n => hg n) hgn hM ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hinner x hx
    _ = ENNReal.ofReal M := by simp
end Matter
end

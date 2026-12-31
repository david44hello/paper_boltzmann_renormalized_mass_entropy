-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem window_mean_value {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {f' : V → V →L[ℝ] F}
    {s : Set V} {K : ℝ} {x z : V} (hs : Convex ℝ s)
    (hf : ∀ v, HasFDerivAt f (f' v) v)
    (hb : ∀ v ∈ s, ‖f' v‖ ≤ K) (hx : x ∈ s) (hz : z ∈ s) :
    ‖f z - f x‖ ≤ K * ‖z - x‖ := by
  have hw : ∀ v ∈ s, HasFDerivWithinAt f (f' v) s v :=
    fun v _ => (hf v).hasFDerivWithinAt
  apply hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hw hb <;> assumption

theorem midpoint_bound {χ : Gas} (h : RadialTest χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : V,
      |χ (x+y) + χ (x-y) - 2*χ x| ≤ C * ‖y‖^2 := by
  obtain ⟨C, hC⟩ := h.2.2
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  have hd : Differentiable ℝ χ :=
    h.2.1.differentiable (by norm_num)
  have hcd : ContDiff ℝ 1 (fderiv ℝ χ) :=
    h.2.1.fderiv_right (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ χ) :=
    hcd.differentiable (by norm_num)
  have hbound (v : V) : ‖fderiv ℝ (fderiv ℝ χ) v‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hC v).2
  have hLip (x z : V) :
      ‖fderiv ℝ χ z - fderiv ℝ χ x‖ ≤ C * ‖z - x‖ :=
    window_mean_value (f := fderiv ℝ χ) (f' := fderiv ℝ (fderiv ℝ χ))
      (convex_univ : Convex ℝ (univ : Set V))
      (fun v => (hdd v).hasFDerivAt) (fun v _ => hbound v)
      (mem_univ x) (mem_univ z)
  refine ⟨2 * C, by positivity, ?_⟩
  intro x y
  let L := fderiv ℝ χ x
  let g : Gas := fun z => χ z - L z
  have hg (z : V) : HasFDerivAt g (fderiv ℝ χ z - L) z :=
    (hd z).hasFDerivAt.sub L.hasFDerivAt
  have hlocal : ∀ z ∈ Metric.closedBall x ‖y‖,
      ‖fderiv ℝ χ z - L‖ ≤ C * ‖y‖ := by
    intro z hz
    apply (hLip x z).trans
    apply mul_le_mul_of_nonneg_left _ hC₀
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hrem (z : V) (hz : ‖z - x‖ = ‖y‖) :
      |g z - g x| ≤ C * ‖y‖ * ‖y‖ := by
    have hmem : z ∈ Metric.closedBall x ‖y‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.le
    have hest := window_mean_value (convex_closedBall x ‖y‖)
      hg hlocal (Metric.mem_closedBall_self (norm_nonneg y)) hmem
    simpa only [Real.norm_eq_abs, hz] using hest
  have hp := hrem (x + y) (by rw [add_sub_cancel_left])
  have hm := hrem (x - y) (by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg])
  calc
    |χ (x+y) + χ (x-y) - 2*χ x|
        = |(g (x+y) - g x) + (g (x-y) - g x)| := by
          congr 1
          simp only [g, map_add, map_sub]
          ring
    _ ≤ |g (x+y) - g x| + |g (x-y) - g x| :=
      abs_add_le _ _
    _ ≤ C * ‖y‖ * ‖y‖ + C * ‖y‖ * ‖y‖ :=
      add_le_add hp hm
    _ = 2 * C * ‖y‖^2 := by ring

end Matter
end

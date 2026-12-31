-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RampDerivative
public import Matter.Proofs.RampAvg
public import Matter.Proofs.TimeCutTest
public import Matter.Proofs.TimeCutLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem average_deriv (q : ℝ → ℝ) {a T : ℝ} (ha : a ∈ Icc 0 T)
    (hq : ContinuousOn q (Icc 0 T)) (x : ℝ → ℝ)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ x δ ∧ x δ+δ ≤ T ∧ a-2*δ ≤ x δ ∧ x δ+δ ≤ a+2*δ) :
    Tendsto (fun δ => ∫ u in Icc 0 T, q u * deriv (ramp (x δ) δ) u)
      (𝓝[>] 0) (𝓝 (q a)) := by
  apply ramp_average q ha hq (fun δ => deriv (ramp (x δ) δ))
  filter_upwards [h, self_mem_nhdsWithin] with δ hd hδ
  obtain ⟨hc,hp,hz,hi⟩ := ramp_derivative hd.1 hδ hd.2.1
  refine ⟨hc,hp,?_,hi⟩
  intro u hu
  apply hz u
  intro hmem
  exact (not_le.mpr hu) (abs_le.mpr ⟨by linarith [hmem.1,hd.2.2.1],
    by linarith [hmem.2,hd.2.2.2]⟩)

theorem scalar_balance {T s t : ℝ} {q R : ℝ → ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hq : ContinuousOn q (Icc 0 T)) (hr : IntegrableOn R (Icc 0 T))
    (he : scalarEquation T q R) :
    q t - q s = ∫ u in Icc s t, R u := by
  rcases hst.eq_or_lt with heq|hlt
  · subst t
    simp
  have hsm : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < (t-s)/4 :=
    Ioo_mem_nhdsGT (by linarith : 0 < (t-s)/4)
  have hl := average_deriv q (show s ∈ Icc 0 T from ⟨hs,hst.trans ht⟩) hq
    (fun δ => s+δ) (by filter_upwards [hsm] with δ h; exact ⟨by linarith [h.1], by linarith [h.2], by linarith [h.1], by linarith [h.1]⟩)
  have hu := average_deriv q (show t ∈ Icc 0 T from ⟨hs.trans hst,ht⟩) hq
    (fun δ => t-2*δ) (by filter_upwards [hsm] with δ h; exact ⟨by linarith [h.1], by linarith [h.2], by linarith [h.1], by linarith [h.1]⟩)
  have heq : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∫ u in Icc 0 T, q u * deriv (ramp (t-2*δ) δ) u) -
      (∫ u in Icc 0 T, q u * deriv (ramp (s+δ) δ) u) =
      ∫ u in Icc 0 T, R u * timeCut s t δ u := by
    filter_upwards [hsm] with δ hδ
    obtain ⟨hpos,hds⟩ := hδ
    obtain ⟨hρ, hd⟩ := time_cut_test hs ht hpos hds
    have h := he _ hρ
    have hi (a : ℝ) (ha : 0 ≤ a) (ha' : a+δ ≤ T) :
        IntegrableOn (fun u => q u * deriv (ramp a δ) u) (Icc 0 T) :=
      (hq.mul (ramp_derivative ha hpos ha').1.continuousOn).integrableOn_Icc
    have hi₁ := hi (s+δ) (by linarith) (by linarith)
    have hi₂ := hi (t-2*δ) (by linarith) (by linarith)
    have hi₃ : IntegrableOn (fun u => R u * timeCut s t δ u) (Icc 0 T) :=
      hr.mul_continuousOn hρ.1.continuous.continuousOn isCompact_Icc
    simp_rw [hd, mul_sub] at h
    have hi₁₂ : IntegrableOn (fun u => q u * deriv (ramp (s+δ) δ) u -
        q u * deriv (ramp (t-2*δ) δ) u) (Icc 0 T) := hi₁.sub hi₂
    rw [integral_add hi₁₂ hi₃, integral_sub hi₁ hi₂] at h
    linarith only [h]
  exact tendsto_nhds_unique ((hu.sub hl).congr' heq) (time_cut_limit R hs hst ht hr)

end Matter
end

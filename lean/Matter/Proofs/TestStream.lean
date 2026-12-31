-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem smoothOrder_ne_zero : smoothOrder ≠ 0 := by
  intro h
  have h' : ((⊤ : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) := h
  exact ENat.top_ne_zero (WithTop.coe_injective h')

private theorem separable_contDiff {w χ : Gas} (hw : ContDiff ℝ smoothOrder w)
    (hc : ContDiff ℝ smoothOrder χ) :
    ContDiff ℝ smoothOrder (separableTest w χ) := by
  have h1 : ContDiff ℝ smoothOrder (fun p : Phase => w p.1) := hw.comp contDiff_fst
  have h2 : ContDiff ℝ smoothOrder (fun p : Phase => χ p.2) := hc.comp contDiff_snd
  exact h1.mul h2

/-- The support of the product lies in the product of the supports. -/
private theorem separable_compact {w χ : Gas} (hwc : HasCompactSupport w)
    (hcc : HasCompactSupport χ) : HasCompactSupport (separableTest w χ) := by
  have hK : IsCompact (tsupport w ×ˢ tsupport χ) := hwc.isCompact.prod hcc.isCompact
  refine HasCompactSupport.intro hK ?_
  intro p hp
  show w p.1 * χ p.2 = 0
  by_cases h1 : p.1 ∈ tsupport w
  · have h2 : p.2 ∉ tsupport χ := fun h => hp (Set.mem_prod.mpr ⟨h1, h⟩)
    have h3 : χ p.2 = 0 := image_eq_zero_of_notMem_tsupport h2
    simp [h3]
  · have h3 : w p.1 = 0 := image_eq_zero_of_notMem_tsupport h1
    simp [h3]

private theorem stream_continuous {φ : Phase → ℝ} (h : ContDiff ℝ smoothOrder φ) :
    Continuous (stream φ) := by
  have h1 : Continuous (fderiv ℝ φ) := h.continuous_fderiv smoothOrder_ne_zero
  have h2 : Continuous (fun p : Phase => ((p.2, (0 : V)) : Phase)) :=
    continuous_snd.prodMk continuous_const
  exact h1.clm_apply h2

/-- The stream vanishes wherever the derivative does. -/
private theorem stream_compact {φ : Phase → ℝ} (h : HasCompactSupport φ) :
    HasCompactSupport (stream φ) := by
  have h1 : HasCompactSupport (fderiv ℝ φ) := h.fderiv (𝕜 := ℝ)
  refine HasCompactSupport.intro h1.isCompact ?_
  intro p hp
  have h2 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport hp
  show fderiv ℝ φ p (p.2, (0 : V)) = 0
  simp [h2]

theorem separable_smooth {w χ : Gas} (hw : ContDiff ℝ smoothOrder w)
    (hc : ContDiff ℝ smoothOrder χ) (hwc : HasCompactSupport w)
    (hcc : HasCompactSupport χ) :
    ContDiff ℝ smoothOrder (separableTest w χ) ∧ HasCompactSupport (separableTest w χ) ∧
    Continuous (stream (separableTest w χ)) ∧ HasCompactSupport (stream (separableTest w χ)) := by
  have h1 := separable_contDiff hw hc
  have h2 := separable_compact hwc hcc
  exact ⟨h1, h2, stream_continuous h1, stream_compact h2⟩

theorem bounded_stream {φ : State} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ p : Phase, |φ p| ≤ C := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  refine ⟨C, fun p => ?_⟩
  have h := hC p
  rwa [Real.norm_eq_abs] at h
end Matter
end

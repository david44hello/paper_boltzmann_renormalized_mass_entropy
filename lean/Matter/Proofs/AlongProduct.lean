-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem time_product_test {T : ℝ} {ρ : ℝ → ℝ} {φ : Phase → ℝ}
    (hr : testTime T ρ) (hd : ContDiff ℝ smoothOrder φ) (hc : HasCompactSupport φ) :
    KineticTest (Icc 0 T) (fun z => ρ z.1 * φ z.2) ∧
    ∀ z : SpaceTime, along (fun y => ρ y.1 * φ y.2) z =
      deriv ρ z.1 * φ z.2 + ρ z.1 * stream φ z.2 := by
  obtain ⟨hρ, hρc, hρs⟩ := hr
  have hne : smoothOrder ≠ 0 := by simp [smoothOrder]
  constructor
  · -- The product vanishes outside the product of the two supports.
    have hz : ∀ x : ℝ × Phase, x ∉ tsupport ρ ×ˢ tsupport φ → ρ x.1 * φ x.2 = 0 := by
      intro x hx
      by_cases h : x.1 ∈ tsupport ρ
      · have h' : x.2 ∉ tsupport φ := fun h' => hx ⟨h, h'⟩
        rw [image_eq_zero_of_notMem_tsupport h', mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
    have hclosed : IsClosed (tsupport ρ ×ˢ tsupport φ) :=
      (isClosed_tsupport ρ).prod (isClosed_tsupport φ)
    have hcompact : IsCompact (tsupport ρ ×ˢ tsupport φ) :=
      hρc.isCompact.prod hc.isCompact
    have hsub : tsupport (fun z : ℝ × Phase => ρ z.1 * φ z.2) ⊆
        tsupport ρ ×ˢ tsupport φ := by
      refine closure_minimal ?_ hclosed
      intro x hx
      by_contra h
      exact hx (hz x h)
    have h1 : ContDiff ℝ smoothOrder (fun z : ℝ × Phase => ρ z.1) :=
      hρ.comp contDiff_fst
    have h2 : ContDiff ℝ smoothOrder (fun z : ℝ × Phase => φ z.2) :=
      hd.comp contDiff_snd
    refine ⟨h1.mul h2, HasCompactSupport.intro' hcompact hclosed hz, ?_⟩
    rw [interior_Icc]
    intro x hx
    exact ⟨hρs (hsub hx).1, mem_univ _⟩
  · intro z
    have h0 : z.2 = ((z.2.1 + (0 : ℝ) • z.2.2, z.2.2) : Phase) := by simp
    have hline : HasDerivAt (fun h : ℝ => z.2.1 + h • z.2.2) z.2.2 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).smul_const z.2.2).const_add z.2.1
      rw [one_smul] at h
      exact h
    have hcurve : HasDerivAt (fun h : ℝ => ((z.2.1 + h • z.2.2, z.2.2) : Phase))
        ((z.2.2, 0) : Phase) 0 :=
      hline.prodMk (hasDerivAt_const (0 : ℝ) z.2.2)
    have hφ : HasFDerivAt φ (fderiv ℝ φ z.2) z.2 :=
      (hd.differentiable hne z.2).hasFDerivAt
    have h2 : HasDerivAt (fun h : ℝ => φ (z.2.1 + h • z.2.2, z.2.2))
        (stream φ z.2) 0 :=
      hφ.comp_hasDerivAt_of_eq (0 : ℝ) hcurve h0
    have h1 : HasDerivAt (fun h : ℝ => ρ (z.1 + h)) (deriv ρ z.1) 0 := by
      have h : HasDerivAt ρ (deriv ρ z.1) (z.1 + 0) := by
        rw [add_zero]
        exact (hρ.differentiable hne z.1).hasDerivAt
      exact h.comp_const_add z.1 0
    have e : deriv ρ z.1 * φ z.2 + ρ z.1 * stream φ z.2 =
        deriv ρ z.1 * φ (z.2.1 + (0 : ℝ) • z.2.2, z.2.2) +
          ρ (z.1 + 0) * stream φ z.2 := by
      first
        | rw [← h0, add_zero]
        | simp
    have h3 : HasDerivAt
        (fun h : ℝ => ρ (z.1 + h) * φ (z.2.1 + h • z.2.2, z.2.2))
        (deriv ρ z.1 * φ z.2 + ρ z.1 * stream φ z.2) 0 := by
      rw [e]
      exact h1.mul h2
    exact h3.deriv
end Matter
end

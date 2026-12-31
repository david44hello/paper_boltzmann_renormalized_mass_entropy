-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem advect_test {T : ℝ} {ρ : ℝ → ℝ} (hr : testTime T ρ)
    {φ : State} (hd : ContDiff ℝ smoothOrder φ) (hc : HasCompactSupport φ) :
    KineticTest (Icc 0 T) (advectedTest φ ρ) ∧
    ∀ z, along (advectedTest φ ρ) z = deriv ρ z.1 * advect φ z := by
  let S := (fun w : SpaceTime => (w.1,trav w.1 w.2)) '' (tsupport ρ ×ˢ tsupport φ)
  have hs : IsCompact S := (hr.2.1.prod hc).image (by unfold trav; fun_prop)
  have ht : tsupport (advectedTest φ ρ) ⊆ S := by
    apply closure_minimal _ hs.isClosed
    intro z hz
    have h : ρ z.1 ≠ 0 ∧ φ (trav (-z.1) z.2) ≠ 0 :=
      mul_ne_zero_iff.mp hz
    refine ⟨(z.1,trav (-z.1) z.2),⟨subset_closure h.1,subset_closure h.2⟩,?_⟩
    simp [trav]
  refine ⟨⟨?_,hs.of_isClosed_subset isClosed_closure ht,?_⟩,?_⟩
  · have hf : ContDiff ℝ smoothOrder (fun z : SpaceTime => trav (-z.1) z.2) := by
      unfold trav
      fun_prop
    exact (hr.1.comp contDiff_fst).mul (hd.comp hf)
  · rw [interior_Icc]
    intro z hz
    obtain ⟨p,hp,rfl⟩ := ht hz
    exact ⟨hr.2.2 hp.1,mem_univ _⟩
  · intro z
    have he (h : ℝ) : advectedTest φ ρ (z.1+h,z.2.1 + h • z.2.2,z.2.2) =
        ρ (z.1+h) * advect φ z := by
      simp only [advectedTest,advect,trav,neg_add,add_smul,neg_smul]
      congr 3
      abel
    have hh : HasDerivAt (fun h : ℝ => ρ (z.1+h)) (deriv ρ z.1) 0 := by
      have h := (hr.1.differentiable (by simp [smoothOrder]) (z.1+0)).hasDerivAt
      simpa [Function.comp_def] using h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add z.1)
    simp only [along, he]
    exact (hh.mul_const (advect φ z)).deriv
end Matter
end

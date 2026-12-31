-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem jensen_linear {p : Gas} (hc : Continuous p) (h0 : p 0 = 0)
    (he : ∀ z x, p (z+x) + p (z-x) = 2*p z) :
    ∃ u : V, ∀ x, p x = inner ℝ u x := by
  have ha (x y : V) : p (x+y) = p x + p y := by
    let z := (2:ℝ)⁻¹ • (x+y)
    let w := (2:ℝ)⁻¹ • (x-y)
    have h₁ := he z z
    have h₂ := he z w
    rw [show z+z=x+y by unfold z; module,sub_self,h0,add_zero] at h₁
    rw [show z+w=x by unfold z w; module,show z-w=y by unfold z w; module] at h₂
    exact h₁.trans h₂.symm
  let F : V →+ ℝ := ⟨⟨p,h0⟩,ha⟩
  let G : V →L[ℝ] ℝ := F.toRealLinearMap hc
  refine ⟨(InnerProductSpace.toDual ℝ V).symm G,?_⟩
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  rfl
end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem quad_closed {E : Set V}
    (hi : ∀ c, (∀ x ∈ E, quad c x = 0) → c = 0)
    (c : ℕ → Params) (f : Gas)
    (h : ∀ x ∈ E, Tendsto (fun n => quad (c n) x) atTop (𝓝 (f x))) :
    ∃ q : Params, ∀ x, Tendsto (fun n => quad (c n) x) atTop (𝓝 (quad q x)) := by
  let L : Params →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun p x => quad p x
      map_add' := by
        intro p q
        ext x
        simp [quad,inner_add_left]; ring
      map_smul' := by
        intro r p
        ext x
        simp [quad,real_inner_smul_left]; ring }
  have hin : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    exact hi p fun x hx => congrFun (LinearMap.mem_ker.mp hp) ⟨x,hx⟩
  have he := LinearMap.isClosedEmbedding_of_injective hin
  have ht : Tendsto (fun n => L (c n)) atTop (𝓝 (fun x : E => f x)) :=
    tendsto_pi_nhds.mpr fun x => h x x.property
  obtain ⟨q,hq⟩ := he.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun n => mem_range_self (f := L) (c n))
  rw [← hq] at ht
  have hq' : Tendsto c atTop (𝓝 q) := he.isEmbedding.tendsto_nhds_iff.mpr ht
  refine ⟨q,?_⟩
  intro x
  have heval : Continuous (fun p : Params => quad p x) := by unfold quad; fun_prop
  exact (heval.tendsto q).comp hq'
end Matter
end

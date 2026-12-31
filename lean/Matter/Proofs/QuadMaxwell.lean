-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem quad_maxwell {q : Params} (hi : Integrable (fun x => Real.exp (quad q x))) :
    ∃ (a c : ℝ) (u : V), 0 < a ∧ 0 < c ∧ ∀ x, Real.exp (quad q x) = Maxwell a c u x := by
  have hn : q.2.2 < 0 := by
    by_contra! hn
    have hneg : Integrable (fun x => Real.exp (quad q (-x))) :=
      (LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving.integrable_comp_of_integrable hi
    have hc : Integrable (fun _ : V => Real.exp q.1) := by
      apply (hi.add hneg).mono' aestronglyMeasurable_const
      filter_upwards with x
      change ‖Real.exp q.1‖ ≤ Real.exp (quad q x) + Real.exp (quad q (-x))
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      have hp := mul_nonneg hn (sq_nonneg ‖x‖)
      rcases le_total 0 (inner ℝ q.2.1 x) with h|h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by unfold quad; linarith))
          (Real.exp_pos _).le
      · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        simp only [quad,inner_neg_right,norm_neg]
        linarith
    have hfin := (integrable_const_iff.mp hc).resolve_left (Real.exp_pos _).ne'
    have ht := measure_lt_top (volume : Measure V) univ
    rw [measure_univ_of_isAddLeftInvariant] at ht
    exact lt_irrefl _ ht
  let u := (-1/(2*q.2.2)) • q.2.1
  refine ⟨Real.exp (q.1 - q.2.2 * ‖u‖^2),-q.2.2,u,Real.exp_pos _,neg_pos.mpr hn,?_⟩
  intro x
  unfold Maxwell
  rw [← Real.exp_add,norm_sub_sq_real,real_inner_comm u x]
  apply congrArg Real.exp
  have he : inner ℝ u x = -1/(2*q.2.2) * inner ℝ q.2.1 x :=
    real_inner_smul_left _ _ _
  rw [he]
  unfold quad
  field_simp [hn.ne]
  ring
end Matter
end

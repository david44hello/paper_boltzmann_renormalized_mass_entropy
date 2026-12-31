-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- In dimension three, there is a vector of any given norm orthogonal to `z`. -/
private lemma exists_perp_norm (z x : V) : ∃ y : V, inner ℝ y z = 0 ∧ ‖y‖ = ‖x‖ := by
  obtain ⟨K, hzK, hK⟩ : ∃ K : Submodule ℝ V, z ∈ K ∧ Module.finrank ℝ K ≤ 1 := by
    refine ⟨Submodule.span ℝ (Set.range (fun _ : Fin 1 => z)),
      Submodule.subset_span ⟨0, rfl⟩, ?_⟩
    have h := finrank_range_le_card (R := ℝ) (fun _ : Fin 1 => z)
    rw [Fintype.card_fin] at h
    first
      | exact h
      | simpa [Set.finrank] using h
  have hne : Submodule.orthogonal K ≠ ⊥ := by
    intro h0
    have h1 : Module.finrank ℝ (Submodule.orthogonal K) = 0 := by
      rw [h0]
      exact finrank_bot ℝ V
    have h2 := Submodule.finrank_add_finrank_orthogonal K
    have h3 : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨w, hwK, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwz : inner ℝ w z = 0 := Submodule.inner_left_of_mem_orthogonal hzK hwK
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  refine ⟨(‖x‖ / ‖w‖) • w, ?_, ?_⟩
  · rw [real_inner_smul_left, hwz, mul_zero]
  · rw [norm_smul_of_nonneg (by positivity)]
    first
      | exact div_mul_cancel₀ _ hn
      | field_simp

/-- The second difference in direction `x` is unchanged by a shift orthogonal to `x`. -/
private lemma second_diff_shift {p : Gas} (hp : perpSums p) (z x y : V)
    (h : inner ℝ x y = 0) :
    p (z+y+x) + p (z+y-x) - 2*p (z+y) = p (z+x) + p (z-x) - 2*p z := by
  have h1 : p (z+x+y) + p z = p (z+x) + p (z+y) := hp z x y h
  have h2 : p (z+(-x)+y) + p z = p (z+(-x)) + p (z+y) :=
    hp z (-x) y (by rw [inner_neg_left, h, neg_zero])
  have e1 : z+x+y = z+y+x := by abel
  have e2 : z+(-x)+y = z+y-x := by abel
  have e3 : z+(-x) = z-x := (sub_eq_add_neg z x).symm
  rw [e1] at h1
  rw [e2, e3] at h2
  linarith

theorem centered_sums {p : Gas} (hs : sphericalSums p) (hp : perpSums p) (z x : V) :
    p (z+x) + p (z-x) - 2*p z = p x + p (-x) - 2*p 0 := by
  obtain ⟨y, hyz, hn⟩ := exists_perp_norm z x
  have h1 : p (z+x) + p (z-x) = p (z+y) + p (z-y) := hs z x y hn.symm
  have h2 : p (0+x) + p (0-x) = p (0+y) + p (0-y) := hs 0 x y hn.symm
  have h3 := second_diff_shift hp 0 y z hyz
  simp only [zero_add, zero_sub] at h2 h3
  linarith
end Matter
end

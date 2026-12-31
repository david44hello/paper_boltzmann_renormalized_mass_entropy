-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma quad_exists_mem {E : Set V} (hE : volume E ≠ 0) : ∃ x, x ∈ E := by
  by_contra hn
  have hempty : E = ∅ := by
    ext x
    constructor
    · intro hx
      exact absurd ⟨x, hx⟩ hn
    · intro hx
      exact absurd hx (Set.notMem_empty x)
  apply hE
  rw [hempty]
  exact measure_empty

private lemma quad_nontrivial : Nontrivial V := by
  first
    | infer_instance
    | exact Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
    | exact ⟨⟨EuclideanSpace.single 0 1, 0, by simp⟩⟩

/-- A nonzero quadratic coefficient puts the zero set inside a sphere. -/
private lemma quad_coeff_zero {E : Set V} (hE : volume E ≠ 0) (a : ℝ) (b : V) (d : ℝ)
    (h : ∀ x ∈ E, a + inner ℝ b x + d * ‖x‖ ^ 2 = 0) : d = 0 := by
  by_contra hd
  obtain ⟨x0, hx0⟩ := quad_exists_mem hE
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 * d * t = 1 :=
    ⟨(2 * d)⁻¹, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hd)⟩
  have key : ∀ x ∈ E, d * ‖x + t • b‖ ^ 2 = -a + d * ‖t • b‖ ^ 2 := by
    intro x hx
    have h1 := h x hx
    have hcomm : (inner ℝ x b : ℝ) = inner ℝ b x := real_inner_comm _ _
    rw [norm_add_sq_real, real_inner_smul_right, hcomm]
    linear_combination h1 + (inner ℝ b x : ℝ) * ht
  have hsub : E ⊆ Metric.sphere (-(t • b)) ‖x0 + t • b‖ := by
    intro x hx
    have hmul : d * ‖x + t • b‖ ^ 2 = d * ‖x0 + t • b‖ ^ 2 :=
      (key x hx).trans (key x0 hx0).symm
    have hsq : ‖x + t • b‖ ^ 2 = ‖x0 + t • b‖ ^ 2 := mul_left_cancel₀ hd hmul
    have hnorm : ‖x + t • b‖ = ‖x0 + t • b‖ := by
      have hs := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
    rw [mem_sphere_iff_norm, sub_neg_eq_add]
    exact hnorm
  haveI : Nontrivial V := quad_nontrivial
  exact hE (measure_mono_null hsub (Measure.addHaar_sphere volume _ _))

/-- A nonzero linear coefficient puts the zero set inside a translated hyperplane. -/
private lemma quad_linear_zero {E : Set V} (hE : volume E ≠ 0) (a : ℝ) (b : V)
    (h : ∀ x ∈ E, a + inner ℝ b x = 0) : b = 0 := by
  by_contra hb
  obtain ⟨x0, hx0⟩ := quad_exists_mem hE
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ V, ∀ x : V, x ∈ K ↔ (inner ℝ b x : ℝ) = 0 :=
    ⟨{ carrier := {x : V | (inner ℝ b x : ℝ) = 0}
       add_mem' := by
         intro x y hx hy
         have hx' : (inner ℝ b x : ℝ) = 0 := hx
         have hy' : (inner ℝ b y : ℝ) = 0 := hy
         change (inner ℝ b (x + y) : ℝ) = 0
         rw [inner_add_right, hx', hy', add_zero]
       zero_mem' := by
         change (inner ℝ b (0 : V) : ℝ) = 0
         exact inner_zero_right b
       smul_mem' := by
         intro r x hx
         have hx' : (inner ℝ b x : ℝ) = 0 := hx
         change (inner ℝ b (r • x) : ℝ) = 0
         rw [real_inner_smul_right, hx', mul_zero] }, fun x => Iff.rfl⟩
  have hKtop : K ≠ ⊤ := by
    intro htop
    have hm : b ∈ K := by
      rw [htop]
      exact Submodule.mem_top
    have hbb : (inner ℝ b b : ℝ) = 0 := (hK b).1 hm
    exact hb (inner_self_eq_zero.mp hbb)
  have hz : volume (K : Set V) = 0 := Measure.addHaar_submodule volume K hKtop
  have hsub : E ⊆ (fun x : V => x + (-x0)) ⁻¹' (K : Set V) := by
    intro x hx
    change x + (-x0) ∈ K
    rw [hK, inner_add_right, inner_neg_right]
    have h1 := h x hx
    have h2 := h x0 hx0
    linarith
  exact hE (measure_mono_null hsub
    ((measure_preimage_add_right volume (-x0) (K : Set V)).trans hz))

theorem quad_identified {E : Set V} (hE : volume E ≠ 0)
    (c : Params) (h : ∀ x ∈ E, quad c x = 0) : c = 0 := by
  obtain ⟨a, b, d⟩ := c
  have h' : ∀ x ∈ E, a + inner ℝ b x + d * ‖x‖ ^ 2 = 0 := fun x hx => h x hx
  have hd : d = 0 := quad_coeff_zero hE a b d h'
  have h2 : ∀ x ∈ E, a + inner ℝ b x = 0 := by
    intro x hx
    have h1 := h' x hx
    rw [hd, zero_mul, add_zero] at h1
    exact h1
  have hb : b = 0 := quad_linear_zero hE a b h2
  obtain ⟨x0, hx0⟩ := quad_exists_mem hE
  have ha : a = 0 := by
    have h1 := h2 x0 hx0
    rw [hb, inner_zero_left, add_zero] at h1
    exact h1
  rw [ha, hb, hd]
  rfl
end Matter
end

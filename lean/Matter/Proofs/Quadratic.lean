-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.JensenLinear
public import Matter.Proofs.EvenQuadratic
public import Matter.Proofs.SecondDiff

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem cross_difference {p : Gas} (hs : sphericalSums p) : perpSums p := by
  intro z x y h
  have he : ‖x+y‖ = ‖x-y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (x+y)),← Real.sqrt_sq (norm_nonneg (x-y)),
      norm_add_sq_real,norm_sub_sq_real,h]
    simp
  have hh := hs (z + (2:ℝ)⁻¹ • (x+y)) ((2:ℝ)⁻¹ • (x+y)) ((2:ℝ)⁻¹ • (x-y))
    (by simp only [norm_smul,he])
  rw [show z + (2:ℝ)⁻¹ • (x+y) + (2:ℝ)⁻¹ • (x+y) = z+x+y by module,
    add_sub_cancel_right,
    show z + (2:ℝ)⁻¹ • (x+y) + (2:ℝ)⁻¹ • (x-y) = z+x by module,
    show z + (2:ℝ)⁻¹ • (x+y) - (2:ℝ)⁻¹ • (x-y) = z+y by module] at hh
  exact hh

/-- The even and odd parts of a collision invariant are radial quadratic
and linear respectively, after removing the constant. -/
theorem classify_log {p : Gas} (hc : Continuous p) (hs : sphericalSums p) :
    ∃ q : Params, ∀ x, p x = quad q x := by
  have hperp := cross_difference hs
  have hD := centered_sums hs hperp
  let even : Gas := fun x => (p x + p (-x))/2 - p 0
  let odd : Gas := fun x => (p x - p (-x))/2
  have he : ∃ a : ℝ, ∀ x, even x = a * ‖x‖^2 := by
    refine radial_quadratic (((hc.add (hc.comp continuous_neg)).div_const 2).sub continuous_const) ?_ ?_
    · intro x y hxy
      have h := hs 0 x y hxy
      simp only [zero_add,zero_sub] at h
      simp only [even,h]
    · intro x y hxy
      have h := hperp 0 x y hxy
      have h' := hperp 0 (-x) (-y) (by simpa using hxy)
      simp only [zero_add,← neg_add] at h h'
      unfold even
      linarith
  have ho : ∃ u : V, ∀ x, odd x = inner ℝ u x := by
    refine jensen_linear ((hc.sub (hc.comp continuous_neg)).div_const 2) (by simp [odd]) ?_
    intro z x
    have h := hD z x
    have h' := hD (-z) x
    unfold odd
    rw [show -(z + x) = -z - x by abel, show -(z - x) = -z + x by abel]
    linarith
  obtain ⟨a,ha⟩ := he
  obtain ⟨u,hu⟩ := ho
  refine ⟨(p 0,u,a),?_⟩
  intro x
  change p x = p 0 + inner ℝ u x + a*‖x‖^2
  rw [← hu,← ha]
  unfold odd even
  ring

end Matter
end

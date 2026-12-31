-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.MaxwellPrinciple

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem radial_quadratic {p : Gas} (hc : Continuous p)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → p x = p y)
    (hp : ∀ x y, inner ℝ x y = 0 → p (x+y) = p x + p y) :
    ∃ a : ℝ, ∀ x, p x = a * ‖x‖^2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e0 : V := b 0
  let e1 : V := b 1
  have he0 : ‖e0‖ = 1 := b.orthonormal.1 0
  have he1 : ‖e1‖ = 1 := b.orthonormal.1 1
  have horth : inner ℝ e0 e1 = 0 := b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  have hp0 : p 0 = 0 := by
    have h := hp 0 0 (by simp)
    rw [add_zero] at h
    linarith
  have hnorm_sqrt : ∀ (r : ℝ) (e : V), ‖e‖ = 1 → ‖Real.sqrt r • e‖ = Real.sqrt r := by
    intro r e he
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r)]
  let g : ℝ → ℝ := fun t => p (Real.sqrt t • e0)
  have hg_nonpos : ∀ {t : ℝ}, t ≤ 0 → g t = 0 := by
    intro t ht
    change p (Real.sqrt t • e0) = 0
    rw [Real.sqrt_eq_zero_of_nonpos ht, zero_smul, hp0]
  have hg_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → g (s + t) = g s + g t := by
    intro s t hs ht
    have hxy : inner ℝ (Real.sqrt s • e0) (Real.sqrt t • e1) = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    have hsq : ‖Real.sqrt s • e0 + Real.sqrt t • e1‖ ^ 2 = ‖Real.sqrt (s + t) • e0‖ ^ 2 := by
      rw [norm_add_sq_real, hxy, hnorm_sqrt s e0 he0, hnorm_sqrt t e1 he1,
          hnorm_sqrt (s + t) e0 he0, Real.sq_sqrt hs, Real.sq_sqrt ht,
          Real.sq_sqrt (add_nonneg hs ht)]
      ring
    have hnorm_eq : ‖Real.sqrt (s + t) • e0‖ = ‖Real.sqrt s • e0 + Real.sqrt t • e1‖ := by
      calc ‖Real.sqrt (s + t) • e0‖
          = Real.sqrt (‖Real.sqrt (s + t) • e0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (‖Real.sqrt s • e0 + Real.sqrt t • e1‖ ^ 2) := by rw [hsq]
        _ = ‖Real.sqrt s • e0 + Real.sqrt t • e1‖ := Real.sqrt_sq (norm_nonneg _)
    have h1 : g (s + t) = p (Real.sqrt s • e0 + Real.sqrt t • e1) := hr _ _ hnorm_eq
    have h2 : p (Real.sqrt t • e1) = g t :=
      hr _ _ (by rw [hnorm_sqrt t e1 he1, hnorm_sqrt t e0 he0])
    rw [h1, hp _ _ hxy, h2]
  let f : ℝ → ℝ := fun t => g t - g (-t)
  have hf_nonneg : ∀ {t : ℝ}, 0 ≤ t → f t = g t := by
    intro t ht
    change g t - g (-t) = g t
    rw [hg_nonpos (neg_nonpos.mpr ht), sub_zero]
  have hf_nonpos : ∀ {t : ℝ}, t ≤ 0 → f t = -g (-t) := by
    intro t ht
    change g t - g (-t) = -g (-t)
    rw [hg_nonpos ht, zero_sub]
  have hf_neg : ∀ t : ℝ, f (-t) = -f t := by
    intro t
    change g (-t) - g (-(-t)) = -(g t - g (-t))
    rw [neg_neg]
    ring
  have hf_add_nonneg : ∀ s t : ℝ, 0 ≤ s → f (s + t) = f s + f t := by
    intro s t hs
    rcases le_total 0 t with ht | ht
    · rw [hf_nonneg (add_nonneg hs ht), hf_nonneg hs, hf_nonneg ht, hg_add hs ht]
    · rcases le_total 0 (s + t) with hst | hst
      · have h := hg_add hst (by linarith : 0 ≤ -t)
        have hEq : s + t + -t = s := by ring
        rw [hEq] at h
        rw [hf_nonneg hst, hf_nonneg hs, hf_nonpos ht]
        linarith
      · have h := hg_add (by linarith : 0 ≤ -(s + t)) hs
        have hEq : -(s + t) + s = -t := by ring
        rw [hEq] at h
        rw [hf_nonpos hst, hf_nonneg hs, hf_nonpos ht]
        linarith
  have hf_add : ∀ s t : ℝ, f (s + t) = f s + f t := by
    intro s t
    rcases le_total 0 s with hs | hs
    · exact hf_add_nonneg s t hs
    · have h := hf_add_nonneg (-s) (-t) (by linarith)
      have hEq : -s + -t = -(s + t) := by ring
      rw [hEq, hf_neg, hf_neg, hf_neg] at h
      linarith
  have hg_cont : Continuous g :=
    hc.comp (Real.continuous_sqrt.smul continuous_const)
  have hf_cont : Continuous f :=
    hg_cont.sub (hg_cont.comp continuous_neg)
  let F : ℝ →+ ℝ :=
    { toFun := f
      map_zero' := by
        change g 0 - g (-0) = 0
        rw [neg_zero, sub_self]
      map_add' := hf_add }
  have hF_cont : Continuous F := hf_cont
  have hlin : ∀ t : ℝ, f t = f 1 * t := by
    intro t
    have h := map_smul (F.toRealLinearMap hF_cont) t (1:ℝ)
    simp only [smul_eq_mul, mul_one] at h
    change f t = t * f 1 at h
    rw [h, mul_comm]
  refine ⟨f 1, fun x => ?_⟩
  have hnorm_x : ‖x‖ = ‖Real.sqrt (‖x‖ ^ 2) • e0‖ := by
    rw [hnorm_sqrt (‖x‖ ^ 2) e0 he0, Real.sqrt_sq (norm_nonneg x)]
  calc p x
      = g (‖x‖ ^ 2) := hr x (Real.sqrt (‖x‖ ^ 2) • e0) hnorm_x
    _ = f (‖x‖ ^ 2) := (hf_nonneg (sq_nonneg ‖x‖)).symm
    _ = f 1 * ‖x‖ ^ 2 := hlin (‖x‖ ^ 2)
end Matter
end

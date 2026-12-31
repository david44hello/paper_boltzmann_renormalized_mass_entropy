-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.KernelMass

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

lemma pathMass_le {a b x y : ℝ} {ρ : ℝ → ℝ} (hr : IntegrableOn ρ (Icc a b))
    (hn : ∀ x, 0 ≤ ρ x) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    pathMass ρ x y ≤ ∫ y in Icc a b, ρ y := by
  exact setIntegral_mono_set hr (Eventually.of_forall hn)
    (Eventually.of_forall (uIcc_subset_Icc hx hy))

theorem small_kernel :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (a b : ℝ) (ρ : ℝ → ℝ),
      IntegrableOn ρ (Icc a b) → (∀ z, 0 ≤ ρ z) → (∫ y in Icc a b, ρ y) ≤ δ →
      ∀ x ∈ Icc a b, (∫⁻ y in Icc a b, ENNReal.ofReal (ρ y) * kernel (pathMass ρ x y)) ≤
        ENNReal.ofReal (1/4) := by
  obtain ⟨δ,hδ,hu,hsmall⟩ := kernel_log_small
  refine ⟨δ,hδ,hu,?_⟩
  intro a b ρ hr hn h x hx
  have step (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
      (∫⁻ z in Icc 0 (pathMass ρ p q), kernel z) ≤ ENNReal.ofReal (1/8) := by
    have h0 := pathMass_nonneg hn p q
    have h1 := (pathMass_le hr hn hp hq).trans h
    rw [kernel_value ⟨h0,h1.trans hu⟩]
    exact ENNReal.ofReal_le_ofReal (hsmall _ ⟨h0,h1⟩)
  have hab := hx.1.trans hx.2
  have hL := (kernel_halves hx.1 ρ
    (hr.mono_set (Icc_subset_Icc le_rfl hx.2)) hn).2
  have hR := (kernel_halves hx.2 ρ
    (hr.mono_set (Icc_subset_Icc hx.1 le_rfl)) hn).1
  have he : Icc a b = Icc a x ∪ Icc x b := by
    ext y
    simp only [mem_Icc,mem_union]
    constructor
    · rintro ⟨h1,h2⟩
      rcases le_total y x with h|h
      · exact .inl ⟨h1,h⟩
      · exact .inr ⟨h,h2⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨h1,h2.trans hx.2⟩
      · exact ⟨hx.1.trans h1,h2⟩
  rw [he]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [hL,hR]
  refine (add_le_add (step a x (left_mem_Icc.mpr hab) hx)
    (step x b hx (right_mem_Icc.mpr hab))).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Slab

end Matter
end

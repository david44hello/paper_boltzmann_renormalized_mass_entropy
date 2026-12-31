-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.Exchange
public import Matter.Proofs.MidpointCollision
public import Matter.Proofs.TaylorWindow

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem absolute_midpoint {χ : Gas} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ x y : V, |χ (x+y) + χ (x-y) - 2*χ x| ≤ C * ‖y‖^2)
    (v w : V) (σ : Direction) :
    |χ (left v w σ) + χ (right v w σ) - χ v - χ w| ≤ C * ‖v-w‖^2 := by
  have hn : ∀ x y : V,
      |(-χ (x+y)) + (-χ (x-y)) - 2 * (-χ x)| ≤ C * ‖y‖^2 := by
    intro x y
    rw [show (-χ (x+y)) + (-χ (x-y)) - 2 * (-χ x) =
      -(χ (x+y) + χ (x-y) - 2 * χ x) by ring, abs_neg]
    exact hh x y
  have hp := scaled_midpoint (χ := χ) hC hh v w σ 1 one_pos
  have hm := scaled_midpoint (χ := fun u => -χ u) hC hn v w σ 1 one_pos
  simp only [inv_one, one_smul, one_pow, div_one] at hp hm
  exact abs_le.mpr ⟨by linarith only [hm], hp⟩

private theorem angular_difference_bound (f : Direction → ℝ) (hf : Continuous f)
    (x y D : ℝ) (h : ∀ σ, |f σ - x - y| ≤ D) :
    |(∫ σ : Direction, f σ ∂angular) - x - y| ≤ D := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hi : Integrable f angular := by
    refine (integrable_const (μ := angular) (D + |x| + |y|)).mono'
      hf.aestronglyMeasurable ?_
    refine Eventually.of_forall fun σ => ?_
    rw [Real.norm_eq_abs]
    obtain ⟨hl, hu⟩ := abs_le.mp (h σ)
    apply abs_le.mpr
    constructor
    · linarith only [hl, neg_le_abs x, neg_le_abs y]
    · linarith only [hu, le_abs_self x, le_abs_self y]
  have hconst (c : ℝ) : (∫ _ : Direction, c ∂angular) = c := by
    simp [integral_const, Measure.real]
  have hlo : (∫ _ : Direction, -D + x + y ∂angular) ≤
      ∫ σ : Direction, f σ ∂angular := by
    refine integral_mono (integrable_const _) hi ?_
    intro σ
    linarith only [(abs_le.mp (h σ)).1]
  have hhi : (∫ σ : Direction, f σ ∂angular) ≤
      ∫ _ : Direction, D + x + y ∂angular := by
    refine integral_mono hi (integrable_const _) ?_
    intro σ
    linarith only [(abs_le.mp (h σ)).2]
  rw [hconst] at hlo hhi
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem kernel_bounded {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α)
    {χ : Gas} (hc : RadialTest χ) :
    ∃ B : ℝ, ∀ v w, |kernelTest A χ v w| ≤ B := by
  obtain ⟨C, hC, hh⟩ := midpoint_bound hc
  obtain ⟨M, hM⟩ := hc.2.2
  obtain ⟨K, hK⟩ := ha.bounded
  refine ⟨max (C * A 1) (K * (4 * M)), ?_⟩
  intro v w
  unfold kernelTest
  by_cases hvw : v = w
  · rw [if_pos hvw, abs_zero]
    exact le_max_of_le_left (mul_nonneg hC (ha.positive 1 one_pos).le)
  have hz : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
  have hA := ha.positive _ hz
  rw [if_neg hvw, abs_mul, abs_of_pos hA]
  have hf : Continuous (fun σ : Direction =>
      χ (left v w σ) + χ (right v w σ)) := by
    have hl : Continuous (left v w) := by
      unfold left
      fun_prop
    have hr : Continuous (right v w) := by
      unfold right
      fun_prop
    exact (hc.2.1.continuous.comp hl).add (hc.2.1.continuous.comp hr)
  have hmean := angular_difference_bound _ hf (χ v) (χ w)
  by_cases hz1 : ‖v-w‖ ≤ 1
  · have hpow : ‖v-w‖ ^ 2 ≤ ‖v-w‖ ^ a := by
      simpa only [Real.rpow_two] using
        (Real.rpow_le_rpow_of_exponent_ge hz hz1 ha.exponent.2.le)
    have hlower : ‖v-w‖ ^ a * A ‖v-w‖ ≤ A 1 := by
      simpa only [Real.one_rpow, one_mul] using
        (ha.lower (show ‖v-w‖ ∈ Ioc (0 : ℝ) 1 from ⟨hz, hz1⟩)
          (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩) hz1)
    have hs : ‖v-w‖ ^ 2 * A ‖v-w‖ ≤ A 1 :=
      (mul_le_mul_of_nonneg_right hpow hA.le).trans hlower
    have hdiff := hmean (C * ‖v-w‖^2) (absolute_midpoint hC hh v w)
    apply le_max_of_le_left
    refine (mul_le_mul_of_nonneg_left hdiff hA.le).trans ?_
    calc
      A ‖v-w‖ * (C * ‖v-w‖^2) = C * (‖v-w‖^2 * A ‖v-w‖) := by ring
      _ ≤ C * A 1 := mul_le_mul_of_nonneg_left hs hC
  · have hlarge (σ : Direction) :
        |χ (left v w σ) + χ (right v w σ) - χ v - χ w| ≤ 4 * M := by
      obtain ⟨hl₁, hl₂⟩ := abs_le.mp (hM (left v w σ)).1
      obtain ⟨hr₁, hr₂⟩ := abs_le.mp (hM (right v w σ)).1
      obtain ⟨hv₁, hv₂⟩ := abs_le.mp (hM v).1
      obtain ⟨hw₁, hw₂⟩ := abs_le.mp (hM w).1
      apply abs_le.mpr
      constructor
      · linarith only [hl₁, hr₁, hv₂, hw₂]
      · linarith only [hl₂, hr₂, hv₁, hw₁]
    have hdiff := hmean (4 * M) hlarge
    have hk := hK ‖v-w‖ (le_of_not_ge hz1)
    exact le_max_of_le_right (mul_le_mul hk hdiff (abs_nonneg _) (hA.le.trans hk))

end Matter
end

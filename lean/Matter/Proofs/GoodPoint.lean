-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere
public import Matter.Proofs.PairSwap
public import Matter.Proofs.PairEnergy

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma goodWeight_of_far (γ ε : ℝ) (b : ℝ → ℝ) (g : Gas)
    (v w : V) (σ : Direction) (h : far ε v w σ) :
    goodWeight γ ε b g v w σ =
      ENNReal.ofReal (grad γ b v w σ) *
        ENNReal.ofReal (g v * g (child ε v w σ)) := by
  rw [goodWeight, Set.indicator_of_mem (show w ∈ {z | far ε v z σ} from h)]

private lemma good_pair_bound (γ ε : ℝ) (b : ℝ → ℝ) (g : Gas)
    (hp : ∀ v, 0 ≤ g v) (v w : V) (σ : Direction)
    (hv : far ε v w σ) (hw : far ε w v (oppositeDir σ))
    (hc : crossTerm (valuesAt g v w σ) ≤
      g v * g (child ε v w σ) + g w * g (child ε w v (oppositeDir σ))) :
    ENNReal.ofReal (grad γ b v w σ) * ENNReal.ofReal (crossTerm (valuesAt g v w σ)) ≤
      goodWeight γ ε b g v w σ + goodWeight γ ε b g w v (oppositeDir σ) := by
  rw [goodWeight_of_far γ ε b g v w σ hv,
    goodWeight_of_far γ ε b g w v (oppositeDir σ) hw,
    grad_oppositeDir, ← mul_add,
    ← ENNReal.ofReal_add (mul_nonneg (hp v) (hp (child ε v w σ)))
      (mul_nonneg (hp w) (hp (child ε w v (oppositeDir σ))))]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hc) zero_le

theorem good_point (γ : ℝ) (b : ℝ → ℝ) (g : Gas) (hp : ∀ v, 0 ≤ g v)
    (v w : V) (σ : Direction) :
    ENNReal.ofReal (grad γ b v w σ) * ENNReal.ofReal (crossTerm (valuesAt g v w σ)) ≤
    (goodWeight γ 1 b g v w σ + goodWeight γ 1 b g w v (oppositeDir σ)) +
    (goodWeight γ (-1) b g v w σ + goodWeight γ (-1) b g w v (oppositeDir σ)) := by
  have hpos : child 1 v w σ = left v w σ := by
    simp only [child, left, one_smul]
  have hneg : child (-1) v w σ = right v w σ := by
    simp only [child, right, neg_smul, one_smul, smul_neg, sub_eq_add_neg]
  have hswap (ε : ℝ) :
      child ε w v (oppositeDir σ) = child (-ε) v w σ := by
    unfold child
    rw [add_comm w v, norm_sub_rev w v]
    simp only [oppositeDir, smul_neg, neg_smul]
  have hpos' : child 1 w v (oppositeDir σ) = right v w σ := by
    rw [hswap, hneg]
  have hneg' : child (-1) w v (oppositeDir σ) = left v w σ := by
    rw [hswap, neg_neg, hpos]
  obtain ⟨hs, hrw, hrv⟩ := incidence_distances v w σ
  by_cases h : ‖v-w‖^2 ≤ 2 * ‖left v w σ - v‖^2
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
    apply good_pair_bound γ 1 b g hp v w σ
    · rw [far, hpos]
      exact h
    · rw [far, hpos', norm_sub_rev w v, hrw]
      exact h
    · rw [hpos, hpos', crossTerm, valuesAt]
      exact min_le_left _ _
  · have h' : ‖v-w‖^2 ≤ 2 * ‖left v w σ - w‖^2 := by
      linarith only [hs, h]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    apply good_pair_bound γ (-1) b g hp v w σ
    · rw [far, hneg, hrv]
      exact h'
    · rw [far, hneg', norm_sub_rev w v]
      exact h'
    · rw [hneg, hneg', crossTerm, valuesAt]
      exact min_le_right _ _

end Matter
end

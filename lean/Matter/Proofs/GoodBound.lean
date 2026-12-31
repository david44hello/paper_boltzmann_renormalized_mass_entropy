-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GoodPartners
public import Matter.Proofs.GoodPoint
public import Matter.Proofs.GoodFour
public import Matter.Proofs.CollisionConvergence

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Lemmas 6.2–6.3 for the mixed products needed for entropy. The
distance estimate for the inverse replaces the Jacobian computation. -/
theorem good_bound : GoodBound := by
  intro γ
  refine ⟨(2:ℝ)^|γ| * 64 * 4 * 4, by positivity, ?_⟩
  intro b g hb hg hp
  let f := goodWeight γ 1 b g
  let h := goodWeight γ (-1) b g
  let C := ENNReal.ofReal ((2:ℝ)^|γ|) * 64 * 4
  let N := observe (grad γ b) g (fun p => ENNReal.ofReal (incoming p))
  have hC : ENNReal.ofReal ((2:ℝ)^|γ| * 64 * 4 * 4) = C * 4 := by
    unfold C
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [hC]
  have hsum := four_integrals f h (good_weight_borel γ 1 hb hg)
    (good_weight_borel γ (-1) hb hg)
  refine le_trans ?_ (hsum.le.trans ?_)
  · apply lintegral_mono
    intro v
    apply lintegral_mono
    intro w
    apply lintegral_mono
    exact good_point γ b g hp v w
  · have hf := good_partner γ (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) hb hg
    have hh := good_partner γ (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) hb hg
    exact (mul_le_mul_left (add_le_add hf hh) 2).trans_eq
      (show (C*N + C*N)*2 = C*4*N by ring)

theorem collision_limit : LimitStep := limit_of_good good_bound

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Levels

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem choose_next_level {b : ℝ} (hb : 0 < b) (J : ℤ) :
    ∃ l : ℕ, b ≤ (2 : ℝ)^(J + (l:ℤ) + 1) ∧
      (l = 0 ∨ ((2:ℝ)^J ≤ b ∧ ((2:ℝ)^J/b)^(11/20:ℝ) ≤ decay l)) := by
  have hp : 0 < (2:ℝ)^J := by positivity
  by_cases h : b ≤ (2:ℝ)^J
  · refine ⟨0, h.trans ?_, Or.inl rfl⟩
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨l,hl,hl'⟩ := exists_nat_pow_near ((one_le_div hp).mpr (le_of_not_ge h))
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨l, ?_, Or.inr ⟨le_of_not_ge h, ?_⟩⟩
  · rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
    rw [pow_succ] at hl'
    exact ((div_lt_iff₀ hp).mp hl').le.trans_eq (by ring)
  have hlo : (2:ℝ)^J / b ≤ ((2:ℝ)^l)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity), inv_div]
    exact hl
  apply (Real.rpow_le_rpow (by positivity) hlo (by norm_num : (0:ℝ) ≤ 11/20)).trans_eq
  rw [decay, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1
  ring
end Matter
end

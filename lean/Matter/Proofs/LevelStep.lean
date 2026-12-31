-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LevelChoice

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem lower_mono (g : Gas) : Monotone (lowerCount g) := by
  intro i j hij
  have sub (v : V) (hv : below i g v) : below j g v :=
    le_trans hv (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij)
  refine lintegral_mono fun v => lintegral_mono fun w => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' ⟨sub v h.1, sub w h.2⟩)
  all_goals exact zero_le

theorem upper_le_count (g : Gas) (J : ℤ) : upperCount g J ≤ fullCount g := by
  apply lintegral_mono
  intro v
  dsimp only
  split_ifs <;> simp

def upperTail (k : ℕ) (L : ℤ → ℝ≥0∞) (J : ℤ) :=
  ∑' l : ℕ, ENNReal.ofReal (decay l) * L (J + l + 1 + k)

/-- Work with the crossing counts themselves. At each point one term
of the geometric tail suffices. No measurable selection of centers or
normalizing radii is required. -/
theorem point_to_tail {g : Gas} {b : ℝ} {R c : ℝ≥0∞} {k : ℕ}
    (hb : 0 < b) (hN : fullCount g ≤ c * dissipation hard g + c * R)
    (hL : ∀ J : ℤ, b ≤ (2:ℝ)^(J-k) → R ≤ c * lowerCount g J)
    (hW : ∀ J : ℤ, (2:ℝ)^J ≤ b → upperCount g J ≤
        c * dissipation hard g + c * (ENNReal.ofReal (((2:ℝ)^J/b)^(11/20:ℝ)) * R)) :
    (fullCount g ≤ c * dissipation hard g + c * c * ⨆ i : ℕ, lowerCount g i) ∧
    ∀ J, upperCount g J ≤ c * dissipation hard g + c * c * upperTail k (lowerCount g) J := by
  have aux (J : ℤ) (l : ℕ) (h : b ≤ (2:ℝ)^(J + (l:ℤ) + 1)) :
      R ≤ c * lowerCount g (J + l + 1 + k) :=
    hL _ (by rw [add_sub_cancel_right]; exact h)
  constructor
  · obtain ⟨l, hl, _⟩ := choose_next_level hb 0
    refine hN.trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (aux 0 l hl) ?_) (zero_le)
    exact mul_le_mul_of_nonneg_left (le_iSup_of_le (l+1+k) (by push_cast; simp)) (zero_le)
  intro J
  obtain ⟨l, hl, h⟩ := choose_next_level hb J
  have hu : upperCount g J ≤ c * dissipation hard g + c * (ENNReal.ofReal (decay l) * R) := by
    rcases h with rfl | ⟨h₁,h₂⟩
    · simpa [decay] using (upper_le_count g J).trans hN
    exact (hW J h₁).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h₂) (zero_le)) (zero_le)))
  refine hu.trans (add_le_add le_rfl ?_)
  calc c * (ENNReal.ofReal (decay l) * R)
    _ ≤ c * (ENNReal.ofReal (decay l) * (c * lowerCount g (J + l + 1 + k))) := by
      gcongr
      exact aux J l hl
    _ = c * c * (ENNReal.ofReal (decay l) * lowerCount g (J + l + 1 + k)) := by ac_rfl
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le)
      exact le_tsum (f := fun i : ℕ =>
        ENNReal.ofReal (decay i) * lowerCount g (J + i + 1 + k)) l

end Matter
end

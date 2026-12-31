-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem partition_step {a b : ℝ} (h : a < b) (r : ℝ) (hr : 0 < r)
    (P : ℝ → Prop) (hp : ∀ᵐ x, P x) (ha : P a) (hb : P b)
    (R : ℝ → ℝ → Prop)
    (short : ∀ x y, a ≤ x → x < y → y ≤ b → P x → P y → y - x < r → R x y)
    (join : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → P x → P y → P z →
      R x y → R y z → R x z) : R a b := by
  have exists_good : ∀ u v : ℝ, u < v → ∃ z, u < z ∧ z < v ∧ P z := by
    intro u v huv
    by_contra hnone
    have hsub : Ioo u v ⊆ {x | ¬ P x} := fun z hz hpz => hnone ⟨z, hz.1, hz.2, hpz⟩
    have hzero : volume (Ioo u v) = 0 := measure_mono_null hsub (ae_iff.mp hp)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
    linarith
  have step : ∀ (n : ℕ) (x y : ℝ), a ≤ x → x < y → y ≤ b → P x → P y →
      y - x < ((n : ℝ) + 1) * (r / 2) → R x y := by
    intro n
    induction n with
    | zero =>
      intro x y hax hxy hyb hpx hpy hdist
      rw [Nat.cast_zero, zero_add, one_mul] at hdist
      exact short x y hax hxy hyb hpx hpy (by linarith)
    | succ n ih =>
      intro x y hax hxy hyb hpx hpy hdist
      by_cases hlt : y - x < r
      · exact short x y hax hxy hyb hpx hpy hlt
      · have hge : r ≤ y - x := not_lt.mp hlt
        obtain ⟨z, hxz1, hxz2, hpz⟩ := exists_good (x + r / 2) (x + r) (by linarith)
        have hxz : x < z := by linarith
        have hzy : z < y := by linarith
        have hRxz : R x z := short x z hax hxz (by linarith) hpx hpz (by linarith)
        have hzy_dist : y - z < ((n : ℝ) + 1) * (r / 2) := by
          push_cast at hdist
          rw [add_mul, one_mul] at hdist
          linarith
        have hRzy : R z y := ih z y (by linarith) hzy hyb hpz hpy hzy_dist
        exact join x z y hax hxz hzy hyb hpx hpz hpy hRxz hRzy
  have hr2_pos : (0 : ℝ) < r / 2 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (r / 2))
  have h1 : (b - a) / (r / 2) * (r / 2) < (n : ℝ) * (r / 2) :=
    mul_lt_mul_of_pos_right hn hr2_pos
  rw [div_mul_cancel₀ (b - a) (ne_of_gt hr2_pos)] at h1
  have hba : b - a < ((n : ℝ) + 1) * (r / 2) := by
    rw [add_mul, one_mul]
    linarith
  exact step n a b le_rfl h le_rfl ha hb hba

end Matter
end

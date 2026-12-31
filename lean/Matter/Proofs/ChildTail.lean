-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.AngularCap
public import Matter.Proofs.MidpointCollision

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! # Tail estimates for a single flight

The high tail uses the diameter of a sublevel set of the optical depth.
No conditional measures on latitude circles are needed. -/

def flightTime (N : V → ℝ) (u : V) : ℝ :=
  Real.exp (-(N u / |u 0|)) / |u 0|

lemma flight_nn (N : V → ℝ) (u : V) : 0 ≤ flightTime N u := by
  unfold flightTime
  positivity

lemma flight_slow {a z q t : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hq : 0 < q) (ht : 0 < t)
    (he : t < q * (Real.exp (-(z / a)) / a)) : a ≤ q/t ∧ z ≤ q/t := by
  have hp : 0 < a := ha.lt_of_ne (by
    intro h
    subst a
    simp at he
    exact (not_lt_of_ge ht.le) he)
  rw [← mul_div_assoc, lt_div_iff₀ hp] at he
  have hexp := Real.exp_pos (z/a)
  have hexp1 : 1 ≤ Real.exp (z/a) := Real.one_le_exp (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ hexp] at he
  have hle := Real.add_one_le_exp (z/a)
  constructor
  · rw [le_div_iff₀ ht, mul_comm]
    exact (le_mul_of_one_le_right (by positivity) hexp1).trans he.le
  · rw [le_div_iff₀ ht]
    calc
      _ = (t*a) * (z/a) := by field_simp
      _ ≤ (t*a) * Real.exp (z/a) := by gcongr; linarith
      _ ≤ q := he.le

theorem flight_cap {m : ℝ} (hm : 0 < m) (N : V → ℝ)
    (hn : ∀ u z, m * ‖u-z‖ ≤ N u + N z)
    {v w : V} (hq : 0 < ‖v-w‖) {t : ℝ} (ht : 0 < t) :
    angular {σ : Direction | N (left v w σ) ≤ ‖v-w‖ / t} ≤
      ENNReal.ofReal (4 / (m^2 * t^2)) := by
  rcases Set.eq_empty_or_nonempty {σ : Direction | N (left v w σ) ≤ ‖v-w‖ / t}
    with h | ⟨ω, hω⟩
  · rw [h, measure_empty]
    exact bot_le
  change N (left v w ω) ≤ ‖v-w‖ / t at hω
  calc
    _ ≤ angular {σ : Direction | ‖σ.val - ω.val‖ ≤ 4/(m*t)} := by
      apply measure_mono
      intro σ hσ
      change N (left v w σ) ≤ ‖v-w‖ / t at hσ
      change ‖σ.val - ω.val‖ ≤ 4/(m*t)
      have h := (hn (left v w σ) (left v w ω)).trans (add_le_add hσ hω)
      rw [(outgoing_scaled v w σ ω).1] at h
      field_simp at h ⊢
      linarith
    _ ≤ ENNReal.ofReal ((4/(m*t))^2/4) := direction_cap ω _
    _ = _ := by congr 1; rw [div_pow, mul_pow]; ring

end Matter
end

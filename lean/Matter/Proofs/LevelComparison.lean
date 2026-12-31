-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Matter

private lemma dlb_exists_max (a : ℕ → ℝ) (h0 : 0 < a 0)
    (ha : Tendsto a atTop (𝓝 0)) : ∃ m : ℕ, ∀ n : ℕ, a n ≤ a m := by
  have hev : ∀ᶠ n in atTop, a n < a 0 := (tendsto_order.1 ha).2 (a 0) h0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.range (N + 1)) a ⟨0, by simp⟩
  refine ⟨m, fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact hm n (Finset.mem_range.2 hn)
  · have h1 := hN n (by omega)
    have h2 := hm 0 (by simp)
    linarith

private lemma dlb_tendsto {p K₁ K₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hps : p * Real.sqrt 2 < 1) (u : ℕ → ℝ) (hu0 : ∀ n, 0 ≤ u n)
    (hu : ∀ n, u n ≤ K₁ + K₂ * (Real.sqrt 2) ^ n) :
    Tendsto (fun n : ℕ => p ^ n * u n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => p ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
  have h2 : Tendsto (fun n : ℕ => (p * Real.sqrt 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hp0.le (Real.sqrt_nonneg 2)) hps
  have h3 : Tendsto (fun n : ℕ => K₁ * p ^ n + K₂ * (p * Real.sqrt 2) ^ n) atTop (𝓝 0) := by
    have h := (h1.const_mul K₁).add (h2.const_mul K₂)
    rw [mul_zero, mul_zero, add_zero] at h
    exact h
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg hp0.le n) (hu0 n)) (fun n => ?_) h3
  show p ^ n * u n ≤ K₁ * p ^ n + K₂ * (p * Real.sqrt 2) ^ n
  calc p ^ n * u n ≤ p ^ n * (K₁ + K₂ * (Real.sqrt 2) ^ n) :=
        mul_le_mul_of_nonneg_left (hu n) (pow_nonneg hp0.le n)
    _ = K₁ * p ^ n + K₂ * (p * Real.sqrt 2) ^ n := by rw [mul_pow]; ring

private lemma dlb_weight (k l : ℕ) :
    (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ)) * ((2 : ℝ) ^ ((21 : ℝ) / 40)) ^ (k + l + 1)
      = (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k : ℝ) + 1)) * ((2 : ℝ) ^ (-(1 : ℝ) / 40)) ^ l := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e1 : ((2 : ℝ) ^ ((21 : ℝ) / 40)) ^ (k + l + 1)
      = (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k + l + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast]
  have e2 : ((2 : ℝ) ^ (-(1 : ℝ) / 40)) ^ l = (2 : ℝ) ^ (-(1 : ℝ) / 40 * (l : ℝ)) := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast]
  rw [e1, e2, ← Real.rpow_add h2, ← Real.rpow_add h2]
  congr 1
  push_cast
  ring

private lemma dlb_amgm {z x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hz : z ^ 2 = M * x) :
    z ≤ (x + M) / 2 := by
  by_contra h
  have h' : (x + M) / 2 < z := not_le.1 h
  have hy : 0 ≤ (x + M) / 2 := by linarith
  have h3 : 0 < z + (x + M) / 2 := by linarith
  nlinarith [mul_pos (sub_pos.2 h') h3, sq_nonneg (x - M)]

private lemma dlb_rhs_nonneg {A B D C₁ C₂ C₃ G : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hG : 0 ≤ G) :
    0 ≤ 2 * C₁ * A + (2 * C₁ * B * Real.sqrt C₂ + (C₁ * B) ^ 2 * C₃ * G) * D := by
  positivity

private lemma dlb_absorb {A B D C₁ C₂ C₃ G x : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hG : 0 ≤ G) (hx : 0 ≤ x)
    (h : x ≤ C₁ * (A + B * Real.sqrt ((C₂ * D + C₃ * (G * x)) * D))) :
    x ≤ 2 * C₁ * A + (2 * C₁ * B * Real.sqrt C₂ + (C₁ * B) ^ 2 * C₃ * G) * D := by
  have ht0 : 0 ≤ C₃ * G * D * x := by positivity
  have hc : 0 ≤ C₁ * B := mul_nonneg hC₁ hB
  have hs : Real.sqrt ((C₂ * D + C₃ * (G * x)) * D)
      ≤ Real.sqrt C₂ * D + Real.sqrt (C₃ * G * D * x) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hcross : 0 ≤ Real.sqrt C₂ * D * Real.sqrt (C₃ * G * D * x) := by positivity
    have e : (Real.sqrt C₂ * D + Real.sqrt (C₃ * G * D * x)) ^ 2
        = (Real.sqrt C₂) ^ 2 * D ^ 2 + 2 * (Real.sqrt C₂ * D * Real.sqrt (C₃ * G * D * x))
          + (Real.sqrt (C₃ * G * D * x)) ^ 2 := by ring
    rw [e, Real.sq_sqrt hC₂, Real.sq_sqrt ht0]
    have e' : (C₂ * D + C₃ * (G * x)) * D = C₂ * D ^ 2 + C₃ * G * D * x := by ring
    rw [e']
    linarith
  have hz : (C₁ * B * Real.sqrt (C₃ * G * D * x)) ^ 2 = ((C₁ * B) ^ 2 * C₃ * G * D) * x := by
    rw [mul_pow, Real.sq_sqrt ht0]
    ring
  have hM : 0 ≤ (C₁ * B) ^ 2 * C₃ * G * D := by positivity
  have hag := dlb_amgm hx hM hz
  have h1 : C₁ * B * Real.sqrt ((C₂ * D + C₃ * (G * x)) * D)
      ≤ C₁ * B * (Real.sqrt C₂ * D + Real.sqrt (C₃ * G * D * x)) :=
    mul_le_mul_of_nonneg_left hs hc
  have h2 : x ≤ C₁ * A + C₁ * B * Real.sqrt ((C₂ * D + C₃ * (G * x)) * D) := by
    calc x ≤ C₁ * (A + B * Real.sqrt ((C₂ * D + C₃ * (G * x)) * D)) := h
      _ = C₁ * A + C₁ * B * Real.sqrt ((C₂ * D + C₃ * (G * x)) * D) := by ring
  have h3 : C₁ * B * (Real.sqrt C₂ * D + Real.sqrt (C₃ * G * D * x))
      = C₁ * B * Real.sqrt C₂ * D + C₁ * B * Real.sqrt (C₃ * G * D * x) := by ring
  have h4 : 2 * C₁ * A + (2 * C₁ * B * Real.sqrt C₂ + (C₁ * B) ^ 2 * C₃ * G) * D
      = 2 * (C₁ * A) + 2 * (C₁ * B * Real.sqrt C₂ * D) + (C₁ * B) ^ 2 * C₃ * G * D := by ring
  rw [h4]
  rw [h3] at h1
  linarith

/-- Dyadic level comparison from Proposition 9.3 of the earlier paper on nonuniqueness:
if `S(J)` grows at most like `2^(J/2)` and is controlled by a tail sum with exponent `11/20 > 1/2`,
then `S(J)` is bounded uniformly in `J` with constants independent of `C₀`. -/
theorem dyadic_level_bound {A B D C₀ C₁ C₂ C₃ : ℝ} {k₁ : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (S W L : ℤ → ℝ)
    (hS0 : ∀ J, 0 ≤ S J) (hW0 : ∀ J, 0 ≤ W J) (hL0 : ∀ J, 0 ≤ L J)
    (hW_apriori : ∀ J : ℤ, W J ≤ C₀ * (2 : ℝ) ^ J)
    (hL_bound : ∀ J : ℤ, L J ≤ A + B * Real.sqrt (W J * D))
    (hS_le : ∀ J : ℤ, S (J - (k₁ : ℤ)) ≤ C₁ * L J)
    (hW_le : ∀ J : ℤ, Summable (fun l : ℕ => (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ)) * S (J + (l : ℤ) + 1)) →
      W J ≤ C₂ * D + C₃ * ∑' l : ℕ, (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ)) * S (J + (l : ℤ) + 1)) :
    let geom : ℝ := (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k₁ : ℝ) + 1)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 40))
    ∀ J₀ : ℤ, S J₀ ≤ 2 * C₁ * A + (2 * C₁ * B * Real.sqrt C₂ + (C₁ * B) ^ 2 * C₃ * geom) * D := by
  intro geom J₀
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 40) := (Real.rpow_pos_of_pos h2 _).le
  have hr1 : (2 : ℝ) ^ (-(1 : ℝ) / 40) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hQ0 : 0 ≤ (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k₁ : ℝ) + 1)) := (Real.rpow_pos_of_pos h2 _).le
  have hgeom0 : 0 ≤ geom := div_nonneg hQ0 (sub_nonneg.2 hr1.le)
  rcases (hS0 J₀).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact dlb_rhs_nonneg hA hB hD hC₁ hC₃ hgeom0
  -- the weight `p = 2^(-21/40)` and its inverse `q`
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 : ℝ) ^ (-(21 : ℝ) / 40) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ ((21 : ℝ) / 40) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos h2 _
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos h2 _
  have hp1 : p < 1 := by
    rw [hp]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hps : p * Real.sqrt 2 < 1 := by
    rw [hp, Real.sqrt_eq_rpow, ← Real.rpow_add h2]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqp : q * p = 1 := by
    rw [hp, hq, ← Real.rpow_add h2,
      show (21 : ℝ) / 40 + -(21 : ℝ) / 40 = 0 by norm_num, Real.rpow_zero]
  -- growth bound
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ (J₀ + (k₁ : ℤ)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact (zpow_pos h2 _).le
  have hX0 : 0 ≤ C₀ * E * D := mul_nonneg (mul_nonneg hC₀ hE0) hD
  have hu : ∀ n : ℕ, S (J₀ + (n : ℤ))
      ≤ C₁ * A + C₁ * B * Real.sqrt (C₀ * E * D) * (Real.sqrt 2) ^ n := by
    intro n
    have h1 := hS_le (J₀ + (n : ℤ) + (k₁ : ℤ))
    rw [add_sub_cancel_right] at h1
    have h3 := hW_apriori (J₀ + (n : ℤ) + (k₁ : ℤ))
    have hz : (2 : ℝ) ^ (J₀ + (n : ℤ) + (k₁ : ℤ)) = E * 2 ^ n := by
      rw [hE, show J₀ + (n : ℤ) + (k₁ : ℤ) = (J₀ + (k₁ : ℤ)) + (n : ℤ) by ring,
        zpow_add₀ h2.ne', zpow_natCast]
    rw [hz] at h3
    have h4 : Real.sqrt (W (J₀ + (n : ℤ) + (k₁ : ℤ)) * D)
        ≤ Real.sqrt (C₀ * E * D) * (Real.sqrt 2) ^ n := by
      refine Real.sqrt_le_iff.2
        ⟨mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
      have e : (Real.sqrt (C₀ * E * D) * (Real.sqrt 2) ^ n) ^ 2 = C₀ * E * D * 2 ^ n := by
        rw [mul_pow, Real.sq_sqrt hX0, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h2.le]
      rw [e]
      calc W (J₀ + (n : ℤ) + (k₁ : ℤ)) * D ≤ (C₀ * (E * 2 ^ n)) * D :=
            mul_le_mul_of_nonneg_right h3 hD
        _ = C₀ * E * D * 2 ^ n := by ring
    have h5 := hL_bound (J₀ + (n : ℤ) + (k₁ : ℤ))
    have h6 : L (J₀ + (n : ℤ) + (k₁ : ℤ))
        ≤ A + B * (Real.sqrt (C₀ * E * D) * (Real.sqrt 2) ^ n) := by
      have h7 := mul_le_mul_of_nonneg_left h4 hB
      linarith
    calc S (J₀ + (n : ℤ)) ≤ C₁ * L (J₀ + (n : ℤ) + (k₁ : ℤ)) := h1
      _ ≤ C₁ * (A + B * (Real.sqrt (C₀ * E * D) * (Real.sqrt 2) ^ n)) :=
          mul_le_mul_of_nonneg_left h6 hC₁
      _ = C₁ * A + C₁ * B * Real.sqrt (C₀ * E * D) * (Real.sqrt 2) ^ n := by ring
  -- the maximizer
  have hlim : Tendsto (fun n : ℕ => p ^ n * S (J₀ + (n : ℤ))) atTop (𝓝 0) :=
    dlb_tendsto hp0 hp1 hps (fun n : ℕ => S (J₀ + (n : ℤ))) (fun n => hS0 _) hu
  obtain ⟨m, hm⟩ := dlb_exists_max (fun n : ℕ => p ^ n * S (J₀ + (n : ℤ)))
    (by simpa using hpos) hlim
  have hm' : ∀ n : ℕ, p ^ n * S (J₀ + (n : ℤ)) ≤ p ^ m * S (J₀ + (m : ℤ)) := hm
  have hx0 : 0 ≤ S (J₀ + (m : ℤ)) := hS0 _
  have hle : S J₀ ≤ S (J₀ + (m : ℤ)) := by
    have h := hm' 0
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h
    exact h.trans (mul_le_of_le_one_left hx0 (pow_le_one₀ hp0.le hp1.le))
  have hmax : ∀ j : ℕ, S (J₀ + ((m + j : ℕ) : ℤ)) ≤ q ^ j * S (J₀ + (m : ℤ)) := by
    intro j
    have h := hm' (m + j)
    rw [pow_add, mul_assoc] at h
    have h6 : p ^ j * S (J₀ + ((m + j : ℕ) : ℤ)) ≤ S (J₀ + (m : ℤ)) :=
      le_of_mul_le_mul_left h (pow_pos hp0 m)
    have h7 : q ^ j * (p ^ j * S (J₀ + ((m + j : ℕ) : ℤ))) = S (J₀ + ((m + j : ℕ) : ℤ)) := by
      rw [← mul_assoc, ← mul_pow, hqp, one_pow, one_mul]
    calc S (J₀ + ((m + j : ℕ) : ℤ)) = q ^ j * (p ^ j * S (J₀ + ((m + j : ℕ) : ℤ))) := h7.symm
      _ ≤ q ^ j * S (J₀ + (m : ℤ)) := mul_le_mul_of_nonneg_left h6 (pow_nonneg hq0.le j)
  -- the tail sum
  have htail := hW_le (J₀ + (m : ℤ) + (k₁ : ℤ))
  have hterm : ∀ l : ℕ, (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ))
        * S (J₀ + (m : ℤ) + (k₁ : ℤ) + (l : ℤ) + 1)
      ≤ (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k₁ : ℝ) + 1)) * ((2 : ℝ) ^ (-(1 : ℝ) / 40)) ^ l
        * S (J₀ + (m : ℤ)) := by
    intro l
    have hj := hmax (k₁ + l + 1)
    have ej : J₀ + ((m + (k₁ + l + 1) : ℕ) : ℤ)
        = J₀ + (m : ℤ) + (k₁ : ℤ) + (l : ℤ) + 1 := by
      push_cast
      ring
    rw [ej] at hj
    calc (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ)) * S (J₀ + (m : ℤ) + (k₁ : ℤ) + (l : ℤ) + 1)
        ≤ (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ)) * (q ^ (k₁ + l + 1) * S (J₀ + (m : ℤ))) :=
          mul_le_mul_of_nonneg_left hj (Real.rpow_pos_of_pos h2 _).le
      _ = (2 : ℝ) ^ (-(11 : ℝ) / 20 * (l : ℝ)) * q ^ (k₁ + l + 1) * S (J₀ + (m : ℤ)) :=
          (mul_assoc _ _ _).symm
      _ = (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k₁ : ℝ) + 1)) * ((2 : ℝ) ^ (-(1 : ℝ) / 40)) ^ l
        * S (J₀ + (m : ℤ)) := by rw [hq, dlb_weight]
  have hgeo := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left
    ((2 : ℝ) ^ ((21 : ℝ) / 40 * ((k₁ : ℝ) + 1)))).mul_right (S (J₀ + (m : ℤ)))
  have hsum := Summable.of_nonneg_of_le (fun l =>
    mul_nonneg (Real.rpow_nonneg h2.le _) (hS0 _)) hterm hgeo.summable
  have hW := htail hsum
  have hT := hasSum_le hterm hsum.hasSum hgeo
  have hg : (2 : ℝ) ^ ((21 : ℝ) / 40 * ((k₁ : ℝ) + 1)) * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 40))⁻¹
      = geom := (div_eq_mul_inv _ _).symm
  rw [hg] at hT
  have hWb : W (J₀ + (m : ℤ) + (k₁ : ℤ)) ≤ C₂ * D + C₃ * (geom * S (J₀ + (m : ℤ))) := by
    have h8 := mul_le_mul_of_nonneg_left hT hC₃
    linarith
  -- closing the loop
  have h1 := hS_le (J₀ + (m : ℤ) + (k₁ : ℤ))
  rw [add_sub_cancel_right] at h1
  have h5 := hL_bound (J₀ + (m : ℤ) + (k₁ : ℤ))
  have h9 : Real.sqrt (W (J₀ + (m : ℤ) + (k₁ : ℤ)) * D)
      ≤ Real.sqrt ((C₂ * D + C₃ * (geom * S (J₀ + (m : ℤ)))) * D) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hWb hD)
  have h10 : L (J₀ + (m : ℤ) + (k₁ : ℤ))
      ≤ A + B * Real.sqrt ((C₂ * D + C₃ * (geom * S (J₀ + (m : ℤ)))) * D) := by
    have h11 := mul_le_mul_of_nonneg_left h9 hB
    linarith
  have h12 : S (J₀ + (m : ℤ))
      ≤ C₁ * (A + B * Real.sqrt ((C₂ * D + C₃ * (geom * S (J₀ + (m : ℤ)))) * D)) :=
    h1.trans (mul_le_mul_of_nonneg_left h10 hC₁)
  exact hle.trans (dlb_absorb hB hD hC₁ hC₂ hC₃ hgeom0 hx0 h12)

end Matter

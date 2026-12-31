-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Symmetrized
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem clip_eventually_eq {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, clip (Real.exp (-(n : ℝ))) (Real.exp n) x = x := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (Real.log x)),
    ht.eventually (eventually_ge_atTop (-Real.log x))] with n hn hm
  change Real.log x ≤ (n : ℝ) at hn
  change -Real.log x ≤ (n : ℝ) at hm
  have hu : x ≤ Real.exp (n : ℝ) := by
    simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr hn
  have hl : Real.exp (-(n : ℝ)) ≤ x := by
    simpa only [Real.exp_log hx] using
      Real.exp_le_exp.mpr (show -(n : ℝ) ≤ Real.log x by linarith)
  rw [clip, min_eq_right hu, max_eq_right hl]

private theorem pairLog_eventually_eq (q : ℝ × ℝ)
    (ha : 0 ≤ q.1) (hb : 0 ≤ q.2) (hq : q.1 * q.2 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, pairLog n q = Real.log (q.1 * q.2) := by
  have ha' : 0 < q.1 := by
    refine lt_of_le_of_ne ha ?_
    intro h
    exact hq (by rw [← h, zero_mul])
  have hb' : 0 < q.2 := by
    refine lt_of_le_of_ne hb ?_
    intro h
    exact hq (by rw [← h, mul_zero])
  filter_upwards [clip_eventually_eq ha', clip_eventually_eq hb'] with n hn hm
  simp only [pairLog, hn, hm]

private theorem pairLog_zero_left (x : ℝ) :
    Tendsto (fun n => pairLog n (0, x)) atTop atBot := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (Real.log (max 1 x) - b))]
    with n hn
  change Real.log (max 1 x) - b ≤ (n : ℝ) at hn
  let c := clip (Real.exp (-(n : ℝ))) (Real.exp n) x
  have hc : 0 < c := by
    exact lt_of_lt_of_le (Real.exp_pos (-(n : ℝ)))
      (le_max_left _ (min (Real.exp n) x))
  have hlow : Real.exp (-(n : ℝ)) ≤ 1 := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (neg_nonpos.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  have hle : c ≤ max 1 x := by
    change max (Real.exp (-(n : ℝ))) (min (Real.exp n) x) ≤ max 1 x
    exact max_le (hlow.trans (le_max_left _ _))
      ((min_le_right _ _).trans (le_max_right _ _))
  have hz : clip (Real.exp (-(n : ℝ))) (Real.exp n) 0 =
      Real.exp (-(n : ℝ)) := by
    rw [clip, min_eq_right (Real.exp_pos _).le, max_eq_left (Real.exp_pos _).le]
  change Real.log (clip (Real.exp (-(n : ℝ))) (Real.exp n) 0 * c) ≤ b
  rw [hz, Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  linarith only [hn, Real.log_le_log hc hle]

private theorem pairLog_zero (q : ℝ × ℝ) (hq : q.1 * q.2 = 0) :
    Tendsto (fun n => pairLog n q) atTop atBot := by
  rcases q with ⟨a, b⟩
  change a * b = 0 at hq
  rcases mul_eq_zero.mp hq with ha | hb
  · subst a
    exact pairLog_zero_left b
  · subst b
    have heq : (fun n => pairLog n (a, 0)) =
        (fun n => pairLog n (0, a)) := by
      funext n
      dsimp only [pairLog]
      rw [mul_comm]
    rw [heq]
    exact pairLog_zero_left a

private theorem pairLog_gap (p q : ℝ × ℝ) (hp : p.1 * p.2 = 0)
    (ha : 0 ≤ q.1) (hb : 0 ≤ q.2) (hq : 0 < q.1 * q.2) :
    Tendsto (fun n => ((q.1 * q.2 * (pairLog n q - pairLog n p) : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_coe_nhds_top_iff]
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [pairLog_eventually_eq q ha hb hq.ne',
    (tendsto_atBot.1 (pairLog_zero p hp))
      (Real.log (q.1 * q.2) - b / (q.1 * q.2))] with n hn hm
  rw [hn, mul_comm (q.1 * q.2)]
  apply (div_le_iff₀ hq).mp
  linarith only [hm]

private theorem coe_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal r : EReal) = (r : EReal) := by
  change ((ENNReal.ofReal r).toReal : EReal) = (r : EReal)
  rw [ENNReal.toReal_ofReal hr]

theorem pair_limit (p : Quad) (hp : admissiblePair p) :
    Tendsto (fun n => (symCut n p : EReal)) atTop (𝓝 (symD p : EReal)) := by
  rcases hp with ⟨ha, hb, hc, hd⟩
  let x := p.1.1 * p.1.2
  let y := p.2.1 * p.2.2
  have hx : 0 ≤ x := mul_nonneg ha hb
  have hy : 0 ≤ y := mul_nonneg hc hd
  change Tendsto
    (fun n => (((x - y) * (pairLog n p.1 - pairLog n p.2) : ℝ) : EReal))
    atTop (𝓝 (diss x y : EReal))
  unfold diss
  by_cases hxy : x = y
  · rw [if_pos hxy]
    simpa [hxy] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : EReal)) atTop (𝓝 0))
  rw [if_neg hxy]
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun h => hxy (hx0.trans h.symm)
    have hy' : 0 < y := lt_of_le_of_ne hy hy0.symm
    rw [if_pos (Or.inl hx0)]
    have he : ∀ n : ℕ, (x - y) * (pairLog n p.1 - pairLog n p.2) =
        y * (pairLog n p.2 - pairLog n p.1) := by
      intro n
      rw [hx0]
      ring
    simp only [he]
    exact pairLog_gap p.1 p.2 hx0 hc hd hy'
  have hx' : 0 < x := lt_of_le_of_ne hx (fun h => hx0 h.symm)
  by_cases hy0 : y = 0
  · rw [if_pos (Or.inr hy0)]
    simp only [hy0, sub_zero]
    exact pairLog_gap p.2 p.1 hy0 ha hb hx'
  have hy' : 0 < y := lt_of_le_of_ne hy (fun h => hy0 h.symm)
  rw [if_neg (show ¬ (x = 0 ∨ y = 0) from fun h => h.elim hx0 hy0),
    Real.log_div hy0 hx0]
  have hnn : 0 ≤ (y - x) * (Real.log y - Real.log x) := by
    rcases le_total x y with h | h
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (Real.log_le_log hx' h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.log_le_log hy' h))
  rw [coe_ofReal_nonneg hnn]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [pairLog_eventually_eq p.1 ha hb hx0,
    pairLog_eventually_eq p.2 hc hd hy0] with n hn hm
  rw [hn, hm]
  exact congrArg (fun z : ℝ => (z : EReal))
    (show (y - x) * (Real.log y - Real.log x) =
      (x - y) * (Real.log x - Real.log y) by ring)

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance
public import Matter.Proofs.DissPoint

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem high_threshold {κ L : ℝ} (hk : 0 < κ) (hL : 1 ≤ L) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, ∀ x ≥ κ*r, ∀ y : ℝ, 0 ≤ y → y ≤ L^2 →
      ENNReal.ofReal ((κ/8)*r*Real.log r) ≤ diss x y := by
  have h₁ : Tendsto (fun r : ℝ => κ*r) atTop atTop :=
    tendsto_id.const_mul_atTop hk
  have h₂ : Tendsto (fun r : ℝ => κ*r^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).const_mul_atTop hk
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    ((h₁.eventually (eventually_ge_atTop (2*L^2))).and
      (h₂.eventually (eventually_ge_atTop (L^2)))))
  refine ⟨R,(hR R le_rfl).1,?_⟩
  intro r hr x hx y hy hy'
  obtain ⟨hp,ha,hb⟩ := hR r hr
  refine diss_large hx hk hy hp (by linarith) ?_
  have hr0 : 0 < r := zero_lt_one.trans_le hp
  apply le_trans (mul_le_mul_of_nonneg_right (hy'.trans hb) (Real.rpow_nonneg hr0.le _))
  rw [mul_assoc,← Real.rpow_add hr0,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  exact hx
end Matter
end

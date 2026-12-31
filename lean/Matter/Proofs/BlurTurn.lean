-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.TurnBalance
public import Matter.Proofs.TurnSmall
public import Matter.Proofs.SphereConnect
public import Matter.Proofs.BlurContinuous

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem turn_energy (R : Rotation) (p q : Phase) :
    ‖(rotatePair R p).1 - (rotatePair R q).1‖ ^ 2 +
      ‖(rotatePair R p).2 - (rotatePair R q).2‖ ^ 2 =
    ‖p.1-q.1‖ ^ 2 + ‖p.2-q.2‖ ^ 2 := by
  have hs : ((rotatePair R p).1 - (rotatePair R q).1) +
      ((rotatePair R p).2 - (rotatePair R q).2) = p.1-q.1 + (p.2-q.2) := by
    rw [sub_add_sub_comm,turn_sum,turn_sum]
    abel
  have hd : ((rotatePair R p).1 - (rotatePair R q).1) -
      ((rotatePair R p).2 - (rotatePair R q).2) = R (p.1-q.1 - (p.2-q.2)) := by
    rw [sub_sub_sub_comm,turn_diff,turn_diff,← map_sub]
    congr 1
    abel
  have h := parallelogram_law_with_norm ℝ
    ((rotatePair R p).1 - (rotatePair R q).1) ((rotatePair R p).2 - (rotatePair R q).2)
  rw [hs,hd,R.norm_map] at h
  linarith only [h,parallelogram_law_with_norm ℝ (p.1-q.1) (p.2-q.2)]

theorem blur_turn {R : Rotation} {g : Gas} (h : equalWeights g R) (r : ℝ) :
    equalWeightsAll (blur r g) R := by
  intro p
  let H : Phase → Phase → ℝ := fun x y =>
    g y.1 * weight r (x.1-y.1) * (g y.2 * weight r (x.2-y.2))
  have hpair (x : Phase) : blur r g x.1 * blur r g x.2 = ∫ y, H x y := by
    exact (integral_prod_mul (μ := (volume : Measure V)) (ν := (volume : Measure V))
      (fun y => g y * weight r (x.1-y)) (fun y => g y * weight r (x.2-y))).symm
  rw [hpair,hpair,← (rotate_preserve R).1.integral_comp (rotate_preserve R).2 (H (rotatePair R p))]
  apply integral_congr_ae
  filter_upwards [h] with q hq
  have he : weight r ((rotatePair R p).1 - (rotatePair R q).1) *
      weight r ((rotatePair R p).2 - (rotatePair R q).2) =
      weight r (p.1-q.1) * weight r (p.2-q.2) := by
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add]
    simp only [norm_smul,mul_pow,← neg_add,← mul_add,turn_energy]
  unfold H
  rw [mul_mul_mul_comm, hq, he, mul_mul_mul_comm]

theorem spherical_log {g : Gas} (hp : ∀ x, 0 < g x)
    {δ : ℝ} (hd : 0 < δ) (he : ∀ R, smallTurn δ R → equalWeightsAll g R) :
    sphericalSums (fun x => Real.log (g x)) := by
  intro z x y hxy
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy,hx,norm_zero])
    rw [hx,hy]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := hxy ▸ hx'
  obtain ⟨ε,hε,hnear⟩ := nearby_turn hd
  let F (u : Direction) := g (z+‖x‖ • u.val) * g (z-‖x‖ • u.val)
  have hF : ∀ u v : Direction, F u = F v := by
    refine on_unit_sphere hε ?_
    intro u v huv
    obtain ⟨R,hR,hru⟩ := hnear u v (by simpa using u.property) (by simpa using v.property) huv
    let p : Phase := (z+‖x‖ • u.val,z-‖x‖ • u.val)
    have heq : rotatePair R p = (z+‖x‖ • v.val,z-‖x‖ • v.val) := by
      have hdiff : R (p.1-p.2) = ‖x‖ • v.val + ‖x‖ • v.val := by
        simp only [p,map_sub,map_add,map_smul,hru]
        abel
      apply Prod.ext <;> simp only [rotatePair, hdiff,p] <;> module
    have hh := he R hR p
    rw [heq] at hh
    exact hh.symm
  let u : Direction := ⟨‖x‖⁻¹ • x, by simp [Metric.mem_sphere,norm_smul,hx']⟩
  let v : Direction := ⟨‖x‖⁻¹ • y, by simp [Metric.mem_sphere,norm_smul,hx',← hxy]⟩
  have hh := hF u v
  simp only [F,u,v,smul_inv_smul₀ hx'] at hh
  rw [← Real.log_mul (hp _).ne' (hp _).ne', ← Real.log_mul (hp _).ne' (hp _).ne',hh]

end Matter
end

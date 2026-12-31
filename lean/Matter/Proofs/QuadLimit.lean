-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.QuadClosed
public import Matter.Proofs.QuadNull
public import Matter.Proofs.QuadMaxwell

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Pointwise convergence on the part of positive density determines
all five coefficients. Once they converge the limit cannot have zeros. -/
theorem exp_limit {g : Gas} (hg : ∀ᵐ x, 0 ≤ g x) (hz : ¬ ∀ᵐ x, g x = 0)
    (c : ℕ → Params)
    (h : ∀ᵐ x, Tendsto (fun n => Real.exp (quad (c n) x)) atTop (𝓝 (g x))) :
    ∃ q : Params, ∀ᵐ x, g x = Real.exp (quad q x) := by
  let E := {x | 0 < g x ∧ Tendsto (fun n => Real.exp (quad (c n) x)) atTop (𝓝 (g x))}
  have he : volume E ≠ 0 := by
    intro hn
    have hE : ∀ᵐ x, x ∉ E := by
      rw [ae_iff]
      simpa using hn
    apply hz
    filter_upwards [h,hg,hE] with x hx hp hn'
    exact le_antisymm (le_of_not_gt fun ha => hn' ⟨ha,hx⟩) hp
  have hl : ∀ x ∈ E, Tendsto (fun n => quad (c n) x) atTop (𝓝 (Real.log (g x))) := by
    intro x hx
    simpa only [Real.log_exp] using hx.2.log hx.1.ne'
  obtain ⟨q,hq⟩ := quad_closed (quad_identified he) c (fun x => Real.log (g x)) hl
  refine ⟨q,?_⟩
  filter_upwards [h] with x hx
  exact tendsto_nhds_unique hx (hq x).rexp

theorem identify_limit {g : Gas} (hi : Integrable g) (hg : ∀ᵐ x, 0 ≤ g x)
    (hz : ¬ ∀ᵐ x, g x = 0) {M : ℝ} (hM : 0 < M) (c : ℕ → Params)
    (h : ∀ᵐ x, Tendsto (fun n => Real.exp (quad (c n) x)) atTop (𝓝 (M*g x))) :
    ∃ (a b : ℝ) (u : V), 0 < a ∧ 0 < b ∧ g =ᵐ[volume] Maxwell a b u := by
  have hp : ∀ᵐ x, 0 ≤ M*g x := hg.mono fun _ hx => mul_nonneg hM.le hx
  have hn : ¬ ∀ᵐ x, M*g x = 0 := by
    intro he
    exact hz (he.mono fun _ hx => (mul_eq_zero.mp hx).resolve_left hM.ne')
  obtain ⟨q,hq⟩ := exp_limit (g := fun x => M*g x) hp hn c h
  have he : Integrable (fun x => Real.exp (quad q x)) := (hi.const_mul M).congr hq
  obtain ⟨a,b,u,ha,hb,hu⟩ := quad_maxwell he
  refine ⟨a/M,b,u,by positivity,hb,?_⟩
  filter_upwards [hq] with x hx
  rw [hu] at hx
  unfold Maxwell at hx ⊢
  apply mul_left_cancel₀ hM.ne'
  rw [hx]
  field_simp

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.BlurTurn
public import Matter.Proofs.Quadratic
public import Matter.Proofs.QuadLimit
public import Matter.Proofs.BlurConverge
public import Matter.Proofs.BlurScale
public import Matter.Proofs.BlurSections
public import Matter.Proofs.GasShift
public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem gaussian_mass :
    Integrable (weight 1) ∧ 0 < ∫ x, weight 1 x := by
  have he : weight 1 = fun x => Real.exp (-(1:ℝ) * ‖x‖^2) := by
    ext x; simp [weight]
  have hp : 0 < ∫ x, weight 1 x := by
    rw [he,GaussianFourier.integral_rexp_neg_mul_sq_norm (b := (1:ℝ))] <;> positivity
  exact ⟨by by_contra h; exact hp.ne' (integral_undef h),hp⟩

private theorem blur_exp {γ : ℝ} {b : ℝ → ℝ} {g : Gas}
    (hb : AngularCutoff b) (hm : Measurable g) (hi : Integrable g) (hn : ∀ᵐ x, 0 ≤ g x)
    (hz : ¬ ∀ᵐ x, g x = 0) (hd : Detailed (grad γ b) g) {r : ℝ} (hr : 0 < r) :
    ∃ q : Params, ∀ x, (∫ y : V, weight 1 y * g (x - r • y)) = Real.exp (quad q x) := by
  obtain ⟨δ,hδ,hR⟩ := balance_small_turn hb hm hd
  obtain ⟨hc,hp⟩ := blur_regular hi hn hz r
  have hs := spherical_log hp hδ (fun R h => blur_turn (hR R h) r)
  obtain ⟨q,hq⟩ := classify_log (hc.log (fun x => (hp x).ne')) hs
  refine ⟨(Real.log (r⁻¹^3)+q.1,q.2),?_⟩
  intro x
  rw [blur_scale r hr, show quad (Real.log (r⁻¹^3)+q.1,q.2) x =
    Real.log (r⁻¹^3) + quad q x by simp [quad,add_assoc], Real.exp_add, ← hq,
    Real.exp_log (by positivity : 0 < r⁻¹^3),Real.exp_log (hp x)]

private theorem classify_measurable {γ : ℝ} {b : ℝ → ℝ} {g : Gas}
    (hb : AngularCutoff b) (hm : Measurable g) (hi : Integrable g) (hn : ∀ᵐ x, 0 ≤ g x)
    (hz : ¬ ∀ᵐ x, g x = 0) (hd : Detailed (grad γ b) g) :
    ∃ (a c : ℝ) (u : V), 0 < a ∧ 0 < c ∧ g =ᵐ[volume] Maxwell a c u := by
  obtain ⟨hw,hM⟩ := gaussian_mass
  let M := ∫ x, weight 1 x
  let f : ℝ → Gas := fun r x => ∫ y, weight 1 y * g (x-r • y)
  have ht := blur_tendsto hm hi hw (gas_shift hi)
  obtain ⟨r,hr,he⟩ := extract_section (f := f) (g := fun x => M*g x)
    (blur_section hm hi hw) (hi.const_mul M) ht
  choose q hq using fun n => blur_exp hb hm hi hn hz hd (hr n)
  refine identify_limit hi hn hz hM q ?_
  filter_upwards [he] with x hx
  exact hx.congr' (Eventually.of_forall fun n => hq n x)

/-- Isotropic Gaussian smoothing preserves the two-particle product
symmetry. It permits taking real logarithms without presupposing a
positive density or any entropy bound. -/
theorem maxwell_classification : MaxwellStep := by
  intro γ b g hb hi _ hn hd
  by_cases hz : ∀ᵐ x, g x = 0
  · exact Or.inl hz
  let hm := hi.aemeasurable
  let f := hm.mk g
  have he : g =ᵐ[volume] f := hm.ae_eq_mk
  have hp : ∀ᵐ x, 0 ≤ f x := by
    filter_upwards [hn,he] with x h h'
    exact h.trans_eq h'
  have hz' : ¬ ∀ᵐ x, f x = 0 := by
    intro h
    apply hz
    filter_upwards [he,h] with x h₁ h₂
    exact h₁.trans h₂
  have hd' : Detailed (grad γ b) f := by
    filter_upwards [hd,post_eventual (fun v => g v = f v) he] with v hv hv'
    filter_upwards [hv,hv'] with w hw hw'
    filter_upwards [hw,hw'] with σ hσ hσ'
    intro h
    simpa only [hσ'.1,hσ'.2.1,hσ'.2.2.1,hσ'.2.2.2] using hσ h
  obtain ⟨a,c,u,ha,hc,hu⟩ := classify_measurable hb hm.measurable_mk (hi.congr he) hp hz' hd'
  exact Or.inr ⟨a,c,u,ha,hc,he.trans hu⟩

end Matter
end

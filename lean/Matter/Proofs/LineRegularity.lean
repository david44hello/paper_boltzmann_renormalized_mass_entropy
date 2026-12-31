-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.SharpCut

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem beta_local {T : ℝ} {F : Trajectory} {B : Kernel}
    (sol : Solution circle B (Icc 0 T) F) {c : ℝ} (hc : 0 < c) :
    LocallyIntegrableOn (fun z : SpaceTime => softCap c (F z.1 z.2)) (Icc 0 T ×ˢ univ) volume ∧
    LocallyIntegrableOn (fun z : SpaceTime => deriv (softCap c) (F z.1 z.2) * qRate B F z)
      (Icc 0 T ×ˢ univ) volume := by
  have hcl : IsLocallyClosed (Icc 0 T ×ˢ (univ : Set Phase)) :=
    (isClosed_Icc.prod isClosed_univ).isLocallyClosed
  have h := soft_allowed hc
  rw [locallyIntegrableOn_iff hcl, locallyIntegrableOn_iff hcl]
  constructor
  · intro K hK hk
    have hm := h.1.continuous.comp_aestronglyMeasurable sol.measurable
    refine (integrableOn_const (C := c+1) hk.measure_lt_top.ne).mono'
      (hm.mono_measure (Measure.restrict_mono hK le_rfl)) ?_
    filter_upwards [(density_nonneg_ae sol).filter_mono
      (ae_mono (Measure.restrict_mono hK le_rfl))] with z hz
    rw [Real.norm_eq_abs]
    exact soft_bound hc hz
  intro K hK hk
  have hm := ((h.1.continuous_deriv le_rfl).measurable.comp_aemeasurable
    sol.measurable.aemeasurable).mul (q_measurable_whole sol)
  let f := Function.uncurry F
  have hi (b : Bool) : IntegrableOn (fun z => (eventRate B F b z).toReal / (1+f z)) K :=
    (sol.rates b).2.integrableOn_compact_subset hK hk
  obtain ⟨C,hC⟩ := h.2
  refine (((hi true).sub (hi false)).abs.const_mul C).mono'
    (hm.aestronglyMeasurable.mono_measure (Measure.restrict_mono hK le_rfl)) ?_
  filter_upwards [(density_nonneg_ae sol).filter_mono
    (ae_mono (Measure.restrict_mono hK le_rfl))] with z hz
  change ‖deriv (softCap c) (f z) * qRate B F z‖ ≤ C *
    |(eventRate B F true z).toReal/(1+f z) - (eventRate B F false z).toReal/(1+f z)|
  have hp : 0 < 1 + f z := add_pos_of_pos_of_nonneg zero_lt_one hz
  rw [Real.norm_eq_abs, abs_mul, ← sub_div, abs_div, abs_of_pos hp, ← mul_div_assoc,
    le_div_iff₀ hp]
  have he : qRate B F z = (eventRate B F true z).toReal - (eventRate B F false z).toReal := rfl
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right (hC (f z) hz) (abs_nonneg (qRate B F z))]

theorem ceiling_pos (J : ℤ) (v : V) : 0 < lineCeiling J v := by
  unfold lineCeiling
  positivity

theorem ceiling_le (J : ℤ) (v : V) : lineCeiling J v ≤ (2:ℝ)^J := by
  exact div_le_self (by positivity) (Real.one_le_rpow (by simp) (by norm_num))

theorem below_iff (J : ℤ) (g : Gas) (v : V) :
    below J g v ↔ g v ≤ lineCeiling J v := by
  rw [below, lineCeiling, le_div_iff₀ (by positivity), mul_comm]

theorem cap_lines (lin : LinearTraces) {T : ℝ} {F : Trajectory} (ht : 0 ≤ T)
    (sol : Solution circle hard (Icc 0 T) F) (J : ℤ) :
    ∀ᵐ p : Phase, ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), l t = levelGas F J t (trav t p) ∧
        |deriv l t| ≤ |levelSource F J (t, trav t p)| := by
  let c := (2:ℝ)^J
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨h₁,h₂⟩ := beta_local sol hc
  have h := lin T _ _ ht h₁ h₂ (sol.equation _ (soft_allowed hc))
  filter_upwards [h] with p hp
  obtain ⟨l,ha,hl⟩ := hp
  let d := lineCeiling J p.2
  let m := fun t => min (l t) d
  have hm : AbsolutelyContinuousOnInterval m 0 T :=
    (LipschitzWith.id.min_const d).comp_absolutelyContinuousOnInterval ha
  refine ⟨m,hm,?_⟩
  filter_upwards [hl] with t ht'
  obtain ⟨he,hd⟩ := ht'
  let x := F t (trav t p)
  change l t = softCap c x at he
  have hdc : d ≤ c := ceiling_le J p.2
  have hmd : m t = min x d := by
    unfold m
    rw [he]
    rcases le_total x c with h|h
    · rw [soft_identity hc h]
    have hh : d ≤ softCap c x :=
      hdc.trans ((soft_identity hc le_rfl).symm.le.trans (soft_mono c h))
    rw [min_eq_right hh, min_eq_right (hdc.trans h)]
  refine ⟨hmd,?_⟩
  rcases lt_or_ge x d with hxd|hxd
  · have hx := hxd.trans_le hdc
    rw [soft_identity hc hx.le] at he
    have hnear : m =ᶠ[𝓝 t] l := by
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (he.trans_lt hxd))] with u hu
      exact min_eq_left (le_of_lt hu)
    have h' : deriv (softCap c) x = 1 := by
      rw [(soft_deriv _ _).deriv, capSlope, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hcut : x ≤ lineCeiling (J+1) p.2 := hxd.le.trans
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity))
    rw [hnear.deriv_eq, hd.deriv]
    change |deriv (softCap c) x * qRate hard F (t,trav t p)| ≤
      |if x ≤ lineCeiling (J+1) p.2 then qRate hard F (t,trav t p) else 0|
    rw [h',one_mul,ite_eq_left hcut]
  have hlm : IsLocalMax m t := by
    filter_upwards with u
    rw [hmd, min_eq_right hxd]
    exact min_le_right _ _
  rw [hlm.deriv_eq_zero, abs_zero]
  exact abs_nonneg _

end Matter
end

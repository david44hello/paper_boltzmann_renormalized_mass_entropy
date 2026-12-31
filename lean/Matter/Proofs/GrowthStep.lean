-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthBalance
public import Matter.Proofs.GrowthTime
public import Matter.Proofs.Moments

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

theorem choose_radius (d : Data) {δ R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ r : ℝ, Good d r ∧ r ≤ R ∧ r < δ := by
  have hh := d.hh
  obtain ⟨r, hr, hu, _, hband⟩ := oscillating_hyp.bands
    (min (min R δ) (min (1/2) (Real.sqrt d.h))) (by positivity)
  simp only [lt_min_iff] at hu
  have he : r^2 ≤ d.h :=
    (pow_le_pow_left₀ hr.le hu.2.2.le 2).trans_eq (Real.sq_sqrt hh.le)
  exact ⟨r, ⟨hr, hu.2.1.le, he, hband⟩, hu.1.1.le, hu.1.2⟩

theorem growth {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} (hj : Injection J)
    (h : WeakSource osc g J μ) : GrowthStep osc (1/2) μ := by
  intro s t κ hs ht hk hpos hfast hcost hslow
  obtain ⟨l,H,b,hl,hH,hb,hf⟩ := hfast
  obtain ⟨a,ha,hlo⟩ := band_positive hl hH
  obtain ⟨R,u,hR,hsu,hut,hthin⟩ := hslow (κ/512) (by positivity)
  let m := mass g + J t
  have hm : 0 ≤ m := ENNReal.toReal_nonneg.trans
    (weak_mass_bound h hj t s ⟨hs,ht.le⟩)
  let d : Data := ⟨m,κ,l,H,a,b,hm,hk,hl,hH,ha,hb,hlo⟩
  refine ⟨s,u,d.c,m,fun x => cost d (μ x),hsu,d.c_pos,hm,?_,?_⟩
  · unfold cost
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hcost (lintegral_mono_set (Icc_subset_Icc le_rfl hut)))
  intro δ hd
  obtain ⟨r,hr,hrR,hrd⟩ := choose_radius d hd hR
  obtain ⟨hac,hder⟩ := curve_reg h hr.pos hs hsu
  refine ⟨r, curve (weight r) μ g,hr.pos,hrd,hac,?_,?_,?_⟩
  · intro x hx
    rw [curve_eq h hr.pos (hs.trans hx.1)]
    exact le_add_of_nonneg_right (integral_nonneg (weight_nn _))
  · have hu := hs.trans hsu.le
    let : IsFiniteMeasure (μ u) := ⟨lt_top_iff_ne_top.mpr (h.finite u hu)⟩
    rw [curve_eq h hr.pos hu]
    apply add_le_add_right
    have he : (∫ v, weight r v ∂μ u) ≤ ∫ _ : V, r ^ (-3:ℝ) ∂μ u :=
      integral_mono (weight_int hr.pos _) (integrable_const _) (weight_max hr.pos)
    rw [integral_const,smul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (weak_mass_bound h hj t u ⟨hu,hut⟩)
      (Real.rpow_nonneg hr.pos.le _))
  filter_upwards [hder,ae_restrict_mem measurableSet_Icc] with x hx hxu
  intro hy
  have hp := hs.trans hxu.1
  have ht' := hxu.2.trans hut
  let : IsFiniteMeasure (μ x) := ⟨lt_top_iff_ne_top.mpr (h.finite x hp)⟩
  have hfin : collisionFrequency osc (μ x) ≠ ⊤ := by
    intro he
    have hd' := d.hm
    have hp' : 0 < 16 + 2*d.m := by positivity
    apply hy
    rw [cost, he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp').ne']
  rw [hx,curve_eq h hr.pos hp]
  exact rate_bound hr hrR (h.radial x hp) (weak_mass_bound h hj t x ⟨hp,ht'⟩)
    (hpos x ⟨hxu.1, ht'⟩) (hf x ⟨hp,ht'⟩) (hthin x hxu) hfin

end Growth

end Matter
end

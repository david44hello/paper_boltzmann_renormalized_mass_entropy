-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma energy_annulus_bound (ν : Measure V) (h R : ℝ) :
    (∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂ν) ≤
      ENNReal.ofReal h * ν univ +
        (ENNReal.ofReal (R ^ 2) * ν {v : V | ‖v‖ ^ 2 ∈ Icc h (R ^ 2)} +
          (∫⁻ v in {v : V | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ ^ 2) ∂ν)) := by
  classical
  let S : Set V := {v : V | ‖v‖ ^ 2 ∈ Icc h (R ^ 2)}
  let D : Set V := {v : V | R ≤ ‖v‖}
  have hS : MeasurableSet S := by
    have hf : Measurable (fun v : V => ‖v‖ ^ 2) := by fun_prop
    exact hf (show MeasurableSet (Icc h (R ^ 2)) from measurableSet_Icc)
  have hD : MeasurableSet D := by
    have hf : Measurable (fun v : V => ‖v‖) := continuous_norm.measurable
    exact hf (show MeasurableSet (Ici R) from measurableSet_Ici)
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal h +
        (S.indicator (fun _ => ENNReal.ofReal (R ^ 2)) v +
          D.indicator (fun w => ENNReal.ofReal (‖w‖ ^ 2)) v) ∂ν := by
      apply lintegral_mono
      intro v
      by_cases hlo : ‖v‖ ^ 2 < h
      · exact (ENNReal.ofReal_le_ofReal hlo.le).trans
          (le_add_of_nonneg_right bot_le)
      refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      by_cases hvR : R ≤ ‖v‖
      · rw [Set.indicator_of_mem (show v ∈ D from hvR)]
        exact le_add_of_nonneg_left bot_le
      · have hhi : ‖v‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg v) (lt_of_not_ge hvR).le 2
        have hvS : v ∈ S := ⟨le_of_not_gt hlo, hhi⟩
        rw [Set.indicator_of_mem hvS]
        exact (ENNReal.ofReal_le_ofReal hhi).trans
          (le_add_of_nonneg_right bot_le)
    _ = _ := by
      rw [lintegral_add_left measurable_const,
        lintegral_add_left (measurable_const.indicator hS),
        lintegral_indicator hS, lintegral_indicator hD,
        lintegral_const, lintegral_const, Measure.restrict_apply_univ]

theorem uniform_fast_particles (μ : ℝ → Measure V) {m E T : ℝ}
    (hm : 0 < m) (he : 0 < E)
    (hmass : ∀ t ∈ Icc 0 T, μ t univ ≤ ENNReal.ofReal m)
    (hE : ∀ t ∈ Icc 0 T, (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂μ t) = ENNReal.ofReal E)
    (tail : ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 T,
      (∫⁻ v in {v : V | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ ^ 2) ∂μ t) < ENNReal.ofReal (E/4)) :
    ∃ h H c : ℝ, 0 < h ∧ h < H ∧ 0 < c ∧ ∀ t ∈ Icc 0 T,
      ENNReal.ofReal c ≤ μ t {v : V | ‖v‖^2 ∈ Icc h H} := by
  let h := E / (4 * m)
  have hh : 0 < h := by
    dsimp [h]
    positivity
  obtain ⟨R, htail, hR⟩ := (tail.and (eventually_gt_atTop (h + 1))).exists
  let H := R ^ 2
  have hhH : h < H := by
    dsimp [H]
    nlinarith only [hR, hh, sq_nonneg (R - 1)]
  have hH : 0 < H := hh.trans hhH
  let c := E / (2 * H)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hhm : h * m = E / 4 := by
    dsimp [h]
    field_simp [hm.ne']
  have hHc : H * c = E / 2 := by
    dsimp [c]
    field_simp [hH.ne']
  refine ⟨h, H, c, hh, hhH, hc, ?_⟩
  intro t ht
  let S : Set V := {v : V | ‖v‖ ^ 2 ∈ Icc h H}
  change ENNReal.ofReal c ≤ μ t S
  by_contra hbad
  have hsmall : μ t S < ENNReal.ofReal c := lt_of_not_ge hbad
  have hfin : μ t S ≠ ⊤ := (hsmall.trans ENNReal.ofReal_lt_top).ne
  let a := (μ t S).toReal
  have ha : ENNReal.ofReal a = μ t S := ENNReal.ofReal_toReal hfin
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hac : a < c := by
    apply lt_of_not_ge
    intro hca
    apply hbad
    rw [← ha]
    exact ENNReal.ofReal_le_ofReal hca
  have hlt : h * m + (H * a + E / 4) < E := by
    linarith only [hhm, hHc, mul_lt_mul_of_pos_left hac hH]
  have hq : 0 ≤ E / 4 := by positivity
  have hbound :
      ENNReal.ofReal E ≤ ENNReal.ofReal (h * m + (H * a + E / 4)) := by
    calc
      ENNReal.ofReal E = (∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂μ t) :=
        (hE t ht).symm
      _ ≤ ENNReal.ofReal h * μ t univ +
          (ENNReal.ofReal H * μ t S +
            (∫⁻ v in {v : V | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ ^ 2) ∂μ t)) :=
        energy_annulus_bound (μ t) h R
      _ ≤ ENNReal.ofReal h * ENNReal.ofReal m +
          (ENNReal.ofReal H * ENNReal.ofReal a + ENNReal.ofReal (E / 4)) := by
        rw [ha]
        exact add_le_add (mul_le_mul_of_nonneg_left (hmass t ht) bot_le)
          (add_le_add le_rfl (htail t ht).le)
      _ = ENNReal.ofReal (h * m + (H * a + E / 4)) := by
        rw [ENNReal.ofReal_add (mul_nonneg hh.le hm.le)
              (add_nonneg (mul_nonneg hH.le ha0) hq),
            ENNReal.ofReal_add (mul_nonneg hH.le ha0) hq,
            ENNReal.ofReal_mul hh.le, ENNReal.ofReal_mul hH.le]
  exact (not_lt_of_ge hbound) ((ENNReal.ofReal_lt_ofReal_iff he).2 hlt)

end Matter
end

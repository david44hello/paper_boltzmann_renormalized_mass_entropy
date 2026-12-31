-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma coe_ennreal_eq_coe_toReal (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    (x : EReal) = (x.toReal : EReal) := by
  lift x to NNReal using hx
  rfl

theorem limit_quarter {f : ℕ → ℝ} {D : ℝ≥0∞}
    (h : Tendsto (fun n => (↑(4 * f n : ℝ) : EReal)) atTop (𝓝 (D : EReal))) :
    Tendsto (fun n => (↑(f n) : EReal)) atTop (𝓝 (↑(D / 4) : EReal)) := by
  by_cases hD : D = ⊤
  · subst D
    have hdiv : (⊤ : ℝ≥0∞) / 4 = ⊤ :=
      ENNReal.top_div_of_ne_top (by norm_num)
    rw [hdiv]
    change Tendsto _ atTop (𝓝 (⊤ : EReal)) at h
    change Tendsto _ atTop (𝓝 (⊤ : EReal))
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      cases b using EReal.rec with
      | bot =>
        exact Eventually.of_forall fun n => EReal.bot_lt_coe (f n)
      | coe b =>
        have he := h (Ioi_mem_nhds (EReal.coe_lt_top (4 * b)))
        change ∀ᶠ n : ℕ in atTop,
          (↑(4 * b : ℝ) : EReal) < ↑(4 * f n : ℝ) at he
        filter_upwards [he] with n hn
        have hn' : 4 * b < 4 * f n := by exact_mod_cast hn
        have hbn : b < f n := by linarith
        exact_mod_cast hbn
      | top =>
        exact (lt_irrefl _ hb).elim
    · intro b hb
      exact (hb.not_ge le_top).elim
  · have hdiv : D / 4 ≠ ⊤ := ENNReal.div_ne_top hD (by norm_num)
    rw [coe_ennreal_eq_coe_toReal D hD] at h
    have h' : Tendsto (fun n => 4 * f n) atTop (𝓝 D.toReal) :=
      EReal.tendsto_coe.mp h
    have hfour : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [coe_ennreal_eq_coe_toReal _ hdiv, ENNReal.toReal_div, hfour]
    apply EReal.tendsto_coe.mpr
    have hf : (fun n => 4 * f n / 4) = f := by
      funext n
      ring
    simpa only [hf] using h'.div_const (4 : ℝ)

end Matter
end

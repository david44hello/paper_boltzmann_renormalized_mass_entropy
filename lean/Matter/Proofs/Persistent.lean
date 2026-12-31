-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.WindowProof
public import Matter.Proofs.KernelBorel
public import Matter.Proofs.KernelAbsolute
public import Matter.Proofs.WeakInterval
public import Matter.Proofs.AtomDeficit
public import Matter.Proofs.DeficitInterval
public import Matter.Proofs.DoubleFatou
public import Matter.Proofs.Moments

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem uniform_windows {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α) :
    ∃ (B : ℝ) (r : ℕ → ℝ) (χ : ℕ → Gas), 0 ≤ B ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, 0 < r n ∧ Window (χ n) (r n) ∧ ∀ v w, kernelTest A (χ n) v w ≤ B := by
  obtain ⟨C, φ, hc, hw⟩ := window_bound ha
  have h : ∀ n : ℕ, ∃ r, 0 < r ∧ r < 1 / ((n:ℝ) + 1) ∧ A r < 1 / ((n:ℝ) + 1) :=
    fun n => ha.troughs _ (by positivity)
  choose r hr hr' ha' using h
  refine ⟨C*2, r, fun n => φ (r n), by positivity,
    squeeze_zero (fun n => (hr n).le) (fun n => (hr' n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro n
  have h1 : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hle := (hr' n).le.trans h1
  obtain ⟨win, bound⟩ := hw (r n) ⟨hr n, hle⟩
  refine ⟨hr n, win, fun v w => (bound v w).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  nlinarith [hr n, (ha' n).le.trans h1]

/-- The loss on pairs with the first particle at rest controls the entire
off-origin frequency. We pass to the limit twice, first in velocity and
then in time, applying Fatou to nonnegative deficits. -/
theorem persistent_cost {A : ℝ → ℝ} {a α : ℝ} {g : Gas} {J : ℝ → ℝ}
    {μ : ℝ → Measure V} (ha : OscHyp A a α) (hj : Injection J)
    (h : WeakSource A g J μ) : PersistentCost A μ := by
  intro s t κ hs ht hk hpos
  obtain ⟨B, r, χ, hB, hlim, hw⟩ := uniform_windows ha
  let m := mass g + J t
  let D := (μ s).real univ + J t - J s
  let F := ({0} : Set V)ᶜ.indicator (fun v => ENNReal.ofReal (A ‖v‖))
  let f := fun n w => 2 * (B - kernelTest A (χ n) 0 w)
  let R := fun n x => weakRate A (χ n) (μ x)
  let G := fun n x => 2/κ * (B*m^2 - R n x)
  let M := 2/κ * ((t-s)*(B*m^2)+2*D)
  have htime (n : ℕ) : IntegrableOn (G n) (Icc s t) ∧ (∫ x in Icc s t, G n x) ≤ M := by
    obtain ⟨hi, hd⟩ := weak_interval_lower h hs ht.le (hw n).1 (hw n).2.1
    exact deficit_interval ht.le hk hi hd
  have hf (n : ℕ) (x : ℝ) (hx : x ∈ Icc s t) :
      Integrable (f n) (μ x) ∧ (∫ w, f n w ∂μ x) ≤ G n x := by
    obtain ⟨_, win, bound⟩ := hw n
    have hx' := hs.trans hx.1
    have hfin := h.finite x hx'
    letI : IsFiniteMeasure (μ x) := ⟨lt_top_iff_ne_top.mpr hfin⟩
    obtain ⟨hi, hi'⟩ := kernel_iterated_integrable hfin
      (kernel_measurable ha win.regular) (kernel_bounded ha win.regular)
    have hm := weak_mass_bound h hj t x ⟨hx', hx.2⟩
    have hd := weak_deficit hfin hm (hpos x hx) hB bound hi hi'
    refine ⟨((integrable_const B).sub (hi' 0)).const_mul 2, ?_⟩
    unfold f G R weakRate
    rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith only [hd]
  have hl (w : V) : ∀ᶠ n in atTop, F w ≤ ENNReal.ofReal (f n w) := by
    by_cases he : w = 0
    · simp [F, he]
    have hsmall : ∀ᶠ n in atTop, r n < ‖w‖/8 :=
      hlim.eventually (gt_mem_nhds (by positivity : 0 < ‖w‖/8))
    filter_upwards [hsmall] with n hn
    have hloss := loss_at_zero ha (hw n).1 (hw n).2.1 (w := w) (by linarith)
    unfold F f
    rw [indicator_of_mem (by simpa using he : w ∈ ({0} : Set V)ᶜ)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbound := double_fatou (μ := μ) (s := s) (t := t) f G M
    (fun n x hx => (hf n x hx).1)
    (fun n w => mul_nonneg (by norm_num) (sub_nonneg.mpr ((hw n).2.2 0 w))) hl
    (fun n x hx => (hf n x hx).2) (fun n => (htime n).1) (fun n => (htime n).2)
  have heq (x : ℝ) : collisionFrequency A (μ x) = ∫⁻ w, F w ∂μ x := by
    unfold collisionFrequency F
    rw [lintegral_indicator (measurableSet_singleton _).compl]
  simp_rw [heq]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound

end Matter
end

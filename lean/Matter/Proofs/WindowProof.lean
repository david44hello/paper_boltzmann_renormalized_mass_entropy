-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.WindowBuild
public import Matter.Proofs.TaylorWindow
public import Matter.Proofs.AngularCap
public import Matter.Proofs.MidpointCollision
public import Matter.Proofs.WindowAngularBound
public import Matter.Proofs.LowerObs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem small_cap_bound {χ : Gas} {r : ℝ} (hr : 0 < r) (hw : Window χ r)
    (v w : V) (h : v ≠ w) :
    (∫ σ, χ (left v w σ) + χ (right v w σ) ∂angular) ≤ 32 * (r^2 / ‖v-w‖^2) := by
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hR : 0 ≤ 2*r := by positivity
  have hL := image_cap (F := left v w) hR (half_pos hz)
    (fun σ τ => (outgoing_scaled v w σ τ).1)
  have hP := image_cap (F := right v w) hR (half_pos hz)
    (fun σ τ => (outgoing_scaled v w σ τ).2)
  have h0 := angular_window_le hw v w _ (by positivity : 0 ≤ (2*r)^2/(‖v-w‖/2)^2) hL hP
  exact h0.trans_eq (by field_simp; ring)

theorem loss_at_zero {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α)
    {χ : Gas} {r : ℝ} (hr : 0 < r) (hw : Window χ r) {w : V} (hz : 8*r ≤ ‖w‖) :
    kernelTest A χ 0 w ≤ -A ‖w‖ / 2 := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne := (norm_pos_iff.mp hw0).symm
  have h := small_cap_bound hr hw 0 w hwne
  rw [zero_sub, norm_neg] at h
  have hd : r^2 / ‖w‖^2 ≤ 1 / 64 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 8*r by positivity) hz 2]
  rw [kernelTest, if_neg hwne, zero_sub, norm_neg, hw.inner 0 (by simpa using hr.le),
    hw.outer w (by linarith)]
  have hgain : (∫ σ, χ (left 0 w σ) + χ (right 0 w σ) ∂angular) - 1 - 0 ≤ -1/2 :=
    by linarith
  exact (mul_le_mul_of_nonneg_left hgain (ha.positive _ hw0).le).trans_eq (by ring)

private theorem mean_midpoint {φ : Gas} (hφ : Window φ 1)
    {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ x y : V, |φ (x+y) + φ (x-y) - 2*φ x| ≤ C * ‖y‖^2)
    {r : ℝ} (hr : 0 < r) (v w : V) :
    (∫ σ, φ (r⁻¹ • left v w σ) + φ (r⁻¹ • right v w σ) ∂angular) -
      φ (r⁻¹ • v) - φ (r⁻¹ • w) ≤ C * (‖v-w‖^2/r^2) := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let f := fun σ => φ (r⁻¹ • left v w σ) + φ (r⁻¹ • right v w σ)
  let b := C * (‖v-w‖^2/r^2) + φ (r⁻¹ • w) + φ (r⁻¹ • v)
  have hi : Integrable f angular := by
    have hcont : Continuous φ := hφ.regular.2.1.continuous
    have hcl : Continuous (fun σ => r⁻¹ • left v w σ) := by unfold left; fun_prop
    have hcr : Continuous (fun σ => r⁻¹ • right v w σ) := by unfold right; fun_prop
    have hf : Continuous f := (hcont.comp hcl).add (hcont.comp hcr)
    apply (integrable_const (μ := angular) (2:ℝ)).mono' hf.aestronglyMeasurable
    refine ae_of_all _ fun σ => ?_
    dsimp [f]
    rw [abs_le]
    constructor <;> linarith [(hφ.range (r⁻¹ • left v w σ)).1,
      (hφ.range (r⁻¹ • right v w σ)).1, (hφ.range (r⁻¹ • left v w σ)).2,
      (hφ.range (r⁻¹ • right v w σ)).2]
  have hle : (∫ σ, f σ ∂angular) ≤ ∫ _ : Direction, b ∂angular := by
    apply integral_mono hi (integrable_const _)
    intro σ
    exact sub_le_iff_le_add.mp (sub_le_iff_le_add.mp (scaled_midpoint hc hh v w σ r hr))
  rw [integral_const, probReal_univ, one_smul] at hle
  exact sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr hle)

/-- The two ranges in Lemma 2.4(a), with a common constant. -/
theorem window_split {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α) :
    ∃ (D : ℝ) (χ : ℝ → Gas), 0 ≤ D ∧ ∀ r ∈ Ioc 0 1, Window (χ r) r ∧
      ∀ v w, (‖v-w‖ ≤ 1 → kernelTest A (χ r) v w ≤ D * A r) ∧
        (1 ≤ ‖v-w‖ → kernelTest A (χ r) v w ≤ D * r^2) := by
  obtain ⟨φ, hφ⟩ := exists_window
  obtain ⟨C, hc, hC⟩ := midpoint_bound hφ.regular
  obtain ⟨L, hL⟩ := ha.bounded
  have hl := (ha.positive 1 zero_lt_one).le.trans (hL 1 le_rfl)
  let D := C + 32 + 32 * L
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D, fun r v => φ (r⁻¹ • v), hd, ?_⟩
  intro r hr
  have hr0 := hr.1
  have hw := scale_window hφ hr0
  refine ⟨hw, fun v w => ?_⟩
  have hA := ha.positive r hr0
  rw [kernelTest]
  split_ifs with heq
  · exact ⟨fun _ => by positivity, fun _ => by positivity⟩
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hzA := ha.positive _ hz
  let G := (∫ σ, φ (r⁻¹ • left v w σ) + φ (r⁻¹ • right v w σ) ∂angular) -
      φ (r⁻¹ • v) - φ (r⁻¹ • w)
  have hfar : G ≤ 32 * (r^2 / ‖v-w‖^2) := by
    unfold G
    exact (sub_le_self _ (hφ.range _).1).trans
      ((sub_le_self _ (hφ.range _).1).trans (small_cap_bound hr0 hw v w heq))
  constructor
  · intro h1
    have hmin : G ≤ D * min (r^2 / ‖v-w‖^2) (‖v-w‖^2/r^2) := by
      rw [mul_min_of_nonneg _ _ hd]
      exact le_min (hfar.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith)
        (by positivity))) ((mean_midpoint hφ hc hC hr0 v w).trans
          (mul_le_mul_of_nonneg_right (by unfold D; linarith) (by positivity)))
    calc
      _ ≤ A ‖v-w‖ * (D * min (r^2 / ‖v-w‖^2) (‖v-w‖^2/r^2)) :=
        mul_le_mul_of_nonneg_left hmin hzA.le
      _ = D * (min (r^2 / ‖v-w‖^2) (‖v-w‖^2/r^2) * A ‖v-w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_ratio ha hr ⟨hz, h1⟩) hd
  · intro h1
    have hrz : r^2 / ‖v-w‖^2 ≤ r^2 :=
      div_le_self (sq_nonneg _) (one_le_pow₀ h1)
    exact (mul_le_mul_of_nonneg_left hfar hzA.le).trans
      ((mul_le_mul (hL _ h1) (mul_le_mul_of_nonneg_left hrz (by norm_num : (0:ℝ) ≤ 32))
        (by positivity) hl).trans (by unfold D; nlinarith [mul_nonneg hc (sq_nonneg r)]))

theorem window_bound {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α) : WindowBound A := by
  obtain ⟨D, χ, hd, hχ⟩ := window_split ha
  refine ⟨D, χ, hd, fun r hr => ⟨(hχ r hr).1, ?_⟩⟩
  intro v w
  obtain ⟨hsmall, hlarge⟩ := (hχ r hr).2 v w
  rcases le_total ‖v-w‖ 1 with h|h
  · exact (hsmall h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hd)
  · exact (hlarge h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (ha.positive r hr.1).le) hd)

end Matter
end

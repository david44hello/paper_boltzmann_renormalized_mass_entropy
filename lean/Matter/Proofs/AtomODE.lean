-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- We use only the upper bound on the nonnegative integral of the cost.
In particular the comparison also works at times of infinite frequency. -/
theorem log_growth {u : ℝ → ℝ} {Y : ℝ → ℝ≥0∞} {s t c : ℝ} (hst : s ≤ t)
    (hu : ∀ x ∈ Icc s t, 1 ≤ u x) (hc : AbsolutelyContinuousOnInterval u s t)
    (hY : (∫⁻ x in Icc s t, Y x) ≠ ⊤)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s t), Y x ≠ ⊤ →
      (c - (Y x).toReal) * u x ≤ deriv u x) :
    c * (t-s) - (∫⁻ x in Icc s t, Y x).toReal ≤ Real.log (u t) := by
  let l := fun x => Real.log (u x)
  obtain ⟨M, hM⟩ := hc.exists_bound
  have hlog : ContDiffOn ℝ 1 Real.log (Icc 1 M) := by
    refine Real.contDiffOn_log.mono fun x hx => ?_
    exact (zero_lt_one.trans_le hx.1).ne'
  obtain ⟨K,hK⟩ := hlog.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hl : AbsolutelyContinuousOnInterval l s t := by
    apply hK.comp_absolutelyContinuousOnInterval _ hc
    intro x hx
    have hxp := hM x hx
    rw [uIcc_of_le hst] at hx
    exact ⟨hu x hx, (le_abs_self _).trans hxp⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp hl.intervalIntegrable_deriv
  have he := hl.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc] at he
  have hconst : IntegrableOn (fun _ : ℝ => c) (Icc s t) := continuousOn_const.integrableOn_Icc
  let f := fun x => c - deriv l x
  have hfi : IntegrableOn f (Icc s t) := hconst.sub hi
  have hg := hfi.integrable.pos_part
  have hbound : ENNReal.ofReal (∫ x in Icc s t, f x) ≤ ∫⁻ x in Icc s t, Y x := by
    refine (ENNReal.ofReal_le_ofReal (integral_mono hfi hg
      (fun x => le_max_left _ _))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ => le_max_right _ _)]
    apply lintegral_mono_ae
    rw [ae_restrict_iff' measurableSet_Icc] at hd ⊢
    filter_upwards [hc.ae_differentiableAt, hd] with x hx hdx hmem
    by_cases htop : Y x = ⊤
    · rw [htop]; exact le_top
    have hp := zero_lt_one.trans_le (hu x hmem)
    have hx' : DifferentiableAt ℝ u x := hx (by rwa [uIcc_of_le hst])
    have hder : deriv l x = deriv u x / u x := (hx'.hasDerivAt.log hp.ne').deriv
    refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr (max_le ?_ ENNReal.toReal_nonneg)
    ·
      unfold f
      rw [hder]
      linarith only [(le_div_iff₀ hp).mpr (hdx hmem htop)]
  have hval : (∫ _x in Icc s t, c) = c * (t - s) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hle := (ENNReal.ofReal_le_iff_le_toReal hY).mp hbound
  unfold f at hle
  rw [integral_sub hconst hi, hval, he] at hle
  unfold l at hle
  linarith only [hle, Real.log_nonneg (hu s ⟨le_rfl, hst⟩)]

end Matter
end

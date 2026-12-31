-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverProjection

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem cancel_e {c a b : ℝ≥0∞} (hn : c ≠ 0) (ht : c ≠ ⊤)
    (h : a * c = b * c) : a = b := by
  have he := congrArg (· * c⁻¹) h
  simpa only [mul_assoc,ENNReal.mul_inv_cancel hn ht,mul_one] using he

theorem half {x y z w : Measure ℝ} (h : (x+x)+(y+y) = (z+z)+(w+w)) :
    x+y = z+w := by
  ext S _
  have he := congrArg (fun ν : Measure ℝ => ν S) h
  simp only [Measure.add_apply] at he ⊢
  apply cancel_e (c := 2) (by simp) (by simp)
  rw [add_mul,add_mul,mul_two,mul_two,mul_two,mul_two,he]

def side (κ : Model) (f : Flow) (b : Bool) (t T : ℝ) := F f t + sumRate κ f b T

theorem Solution.side_meas (h : Solution κ g J μ f) (b t T) :
    Measurable (side κ f b t T) :=
  (show Measurable (F f t) from h.fm.of_uncurry_left).add (h.sum_meas b T)

theorem Solution.side_iso (h : Solution κ g J μ f) (b t T) :
    Isotropic (weighted (side κ f b t T)) := by
  intro R
  apply invariant_density R.measurePreserving ((h.side_meas b t T).mul E_meas).aemeasurable
  apply ae_of_all
  intro v
  simp only [side,Pi.mul_apply,Pi.add_apply,sumRate,h.rate_rot,E,e,
    LinearIsometryEquiv.norm_map,F,h.same t (R v) v (R.norm_map v)]

theorem Solution.proj_side (h : Solution κ g J μ f) (b) (ht : 0 ≤ t) (T) :
    proj (side κ f b t T) = moment (μ t) + proj (sumRate κ f b T) := by
  rw [h.proj_mass ht]
  unfold side proj weighted
  have hm : Measurable (F f t) := h.fm.of_uncurry_left
  rw [add_mul,withDensity_add_left (hm.mul E_meas),Measure.map_add _ _ e_cont.measurable]

theorem Solution.side_fin (h : Solution κ g J μ f) (b) (ht : 0 ≤ t) (T) :
    IsFiniteMeasure (weighted (side κ f b t T)) := by
  apply finite_of_map
  change IsFiniteMeasure (proj (side κ f b t T))
  rw [h.proj_side b ht]
  have := moment_finite (h.en ht).1
  have := h.proj_finite b T
  infer_instance

theorem Solution.balance (h : Solution κ g J μ f) (ht : 0 ≤ T) :
    side κ f false T T =ᵐ[volume] side κ f true 0 T := by
  have he := energy_identity h.toFamily ht
  rw [input,output,← h.weak.initial,h.proj_leg .in₁,h.proj_leg .in₂,
    h.proj_leg .out₁,h.proj_leg .out₂] at he
  have := h.side_fin false ht T
  have := h.side_fin true (le_refl 0) T
  have eq : weighted (side κ f false T T) = weighted (side κ f true 0 T) := by
    apply iso_ext (h.side_iso _ _ _) (h.side_iso _ _ _)
    change proj _ = proj _
    rw [h.proj_side false ht,h.proj_side true le_rfl]
    exact half he
  unfold weighted at eq
  rw [withDensity_eq_iff_of_sigmaFinite ((h.side_meas _ _ _).mul E_meas).aemeasurable
    ((h.side_meas _ _ _).mul E_meas).aemeasurable] at eq
  filter_upwards [eq,(volume : Measure V).ae_ne 0] with v hv hn
  exact cancel_e (c := E v)
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne' ENNReal.ofReal_ne_top hv

end Recover

end Matter
end

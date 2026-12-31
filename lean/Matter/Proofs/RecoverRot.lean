-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem Solution.piece_rot (h : Solution κ g J μ f) (b t v w σ) (R : V ≃ₗᵢ[ℝ] V) :
    piece κ f t b (R v) (R w) (spin R σ) = piece κ f t b v w σ := by
  have hf (v) : F f t (R v) = F f t v := congrArg ENNReal.ofReal (h.same t _ _ (R.norm_map v))
  have hn : ‖R v - R w‖ = ‖v-w‖ := by rw [← map_sub,R.norm_map]
  have hl : left (R v) (R w) (spin R σ) = R (left v w σ) := by
    simp only [left,spin,map_smul,map_add,hn]
  have hr : right (R v) (R w) (spin R σ) = R (right v w σ) := by
    simp only [right,spin,map_smul,map_add,map_sub,hn]
  rw [piece,piece,hl,hr,hf,hf,hf,hf,W_same κ hn]

theorem Solution.rate_rot (h : Solution κ g J μ f) (b t v) (R : V ≃ₗᵢ[ℝ] V) :
    rate κ f b t (R v) = rate κ f b t v := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  have hvw : Measurable (fun p : V × Direction => (((t,R v),p.1),p.2)) := by fun_prop
  have hm := (h.piece_meas b).comp hvw
  simp only [Function.comp_def] at hm
  have hv : Measurable (fun w => ∫⁻ σ, piece κ f t b (R v) w σ ∂angular) :=
    hm.lintegral_prod_right'
  have hs : Measurable (spin R) := (Exchange.sphereArea_isometry_invariant R).measurable
  rw [h.rate_eq,h.rate_eq]
  have hh := lintegral_map hv R.measurePreserving.measurable (μ := volume)
  rw [R.measurePreserving.map_eq] at hh
  rw [hh]
  apply lintegral_congr
  intro w
  have hm' := hm.comp (show Measurable (fun σ : Direction => (R w,σ)) by fun_prop)
  simp only [Function.comp_def] at hm'
  have ha := lintegral_map hm' (show Measurable (spin R) from hs) (μ := angular)
  rw [sphere_spin R] at ha
  rw [ha]
  exact lintegral_congr fun σ => h.piece_rot b t v w σ R

end Recover

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverFlow

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

def F (f : Flow) (t : ℝ) (v : V) := ENNReal.ofReal (f t v)
def W (κ : Model) (v w : V) := ENNReal.ofReal (coeff κ.A (v-w))
def piece (κ : Model) (f : Flow) (t : ℝ) (b : Bool) (v w : V) (σ : Direction) :=
  W κ v w * (if b then F f t (left v w σ) * F f t (right v w σ) else F f t v * F f t w)

def rate (κ : Model) (f : Flow) (b : Bool) (t : ℝ) (v : V) := collision κ.B (f t) b v

theorem W_meas (κ : Model) : Measurable (Function.uncurry (W κ)) :=
  (κ.meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

theorem W_same (κ : Model) {v w x y : V} (he : ‖v-w‖ = ‖x-y‖) : W κ v w = W κ x y := by
  unfold W coeff
  have hz : v-w = 0 ↔ x-y = 0 := norm_eq_zero.symm.trans ((congrArg (· = 0) he).to_iff.trans norm_eq_zero)
  simp only [hz,he]

theorem Solution.fm (h : Solution κ g J μ f) : Measurable (Function.uncurry (F f)) :=
  h.joint.ennreal_ofReal

theorem Solution.piece_meas (h : Solution κ g J μ f) (b : Bool) :
    Measurable (fun p : ((ℝ × V) × V) × Direction =>
      piece κ f p.1.1.1 b p.1.1.2 p.1.2 p.2) := by
  have hm : Measurable (fun p : ((ℝ × V) × V) × Direction => W κ p.1.1.2 p.1.2) :=
    (W_meas κ).comp (by fun_prop : Measurable (fun p : ((ℝ × V) × V) × Direction => (p.1.1.2,p.1.2)))
  let p : ((ℝ × V) × V) × Direction → Triple := fun x => ((x.1.1.2,x.1.2),x.2)
  have hp : Measurable p := by unfold p; fun_prop
  have hf {q : Triple → V} (hq : Measurable q) : Measurable
      (fun x : ((ℝ × V) × V) × Direction => F f x.1.1.1 (q (p x))) :=
    h.fm.comp (measurable_fst.fst.fst.prodMk (hq.comp hp))
  cases b
  · exact hm.mul ((hf meas₁).mul (hf meas₂))
  · exact hm.mul ((hf meas₃).mul (hf meas₄))

theorem Solution.rate_eq (h : Solution κ g J μ f) (b t v) :
    rate κ f b t v = ∫⁻ w, ∫⁻ σ, piece κ f t b v w σ ∂angular := by
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure V).ae_ne v] with w hw
  apply lintegral_congr
  intro σ
  unfold Model.B piece W F
  rw [← κ.off (sub_ne_zero.mpr hw.symm),ENNReal.ofReal_mul (κ.nn _)]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,ENNReal.ofReal_mul (h.nn _ _)]

theorem Solution.rm (h : Solution κ g J μ f) (b) :
    Measurable (Function.uncurry (rate κ f b)) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  change Measurable (fun x : ℝ × V => rate κ f b x.1 x.2)
  simp only [h.rate_eq]
  exact (h.piece_meas b).lintegral_prod_right'.lintegral_prod_right'

theorem Solution.rms (h : Solution κ g J μ f) (b t) : Measurable (rate κ f b t) :=
  (h.rm b).of_uncurry_left

end Recover

end Matter
end

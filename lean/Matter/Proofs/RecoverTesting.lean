-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverSwap

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

variable {q : Triple → V} {a : V → ℝ≥0∞} {b : Bool}

theorem Solution.rate_obs (h : Solution κ g J μ f) (t b) (a : V → ℝ≥0∞)
    (ha : ∀ v, a v ≠ ⊤) :
    (∫⁻ v, a v * rate κ f b t v) =
    ∫⁻ v, ∫⁻ w, ∫⁻ σ, a v * piece κ f t b v w σ ∂angular := by
  apply lintegral_congr
  intro v
  rw [h.rate_eq,← lintegral_const_mul' _ _ (ha v)]
  exact lintegral_congr fun w => (lintegral_const_mul' _ _ (ha v)).symm

inductive Channel : (Triple → V) → Bool → Prop where
  | in₁ : Channel v₁ false
  | in₂ : Channel v₂ false
  | out₁ : Channel v₃ true
  | out₂ : Channel v₄ true

theorem Channel.role (hc : Channel q b) : Role q := by
  cases hc
  · exact role₁
  · exact role₂
  · exact role₃
  · exact role₄

theorem Solution.channel_eq (h : Solution κ g J μ f) (hc : Channel q b)
    (ht : 0 ≤ t) (ha : Measurable a) (hat : ∀ v, a v ≠ ⊤) :
    (∫⁻ p, a (q p) * ENNReal.ofReal (factor κ p) ∂trials (μ t)) =
      ∫⁻ v, a v * rate κ f b t v := by
  rw [h.total_eq ht ha hc.role,h.rate_obs _ _ _ hat]
  cases hc
  · rfl
  · rw [h.swap₁ t ha]; rfl
  · exact h.outgoing t ha
  · rw [h.swap₃ t ha,h.outgoing t ha]

def sumRate (κ : Model) (f : Flow) (b : Bool) (T : ℝ) (v : V) :=
  ∫⁻ t in Icc 0 T, rate κ f b t v

theorem Solution.sum_meas (h : Solution κ g J μ f) (b T) : Measurable (sumRate κ f b T) :=
  (h.rm b).lintegral_prod_left'

theorem Solution.history_eq (h : Solution κ g J μ f) (hc : Channel q b)
    (T : ℝ) (ha : Measurable a) (hat : ∀ v, a v ≠ ⊤) :
    (∫⁻ p, a (q p) * ENNReal.ofReal (factor κ p) ∂history μ T) =
      ∫⁻ v, a v * sumRate κ f b T v := by
  have hm : Measurable (fun p => a (q p) * ENNReal.ofReal (factor κ p)) :=
    (ha.comp hc.role.meas).mul (factor_meas κ).ennreal_ofReal
  rw [history,Measure.lintegral_bind h.meas_trials.aemeasurable hm.aemeasurable]
  have hf : Measurable (fun p : ℝ × V => a p.2 * rate κ f b p.1 p.2) :=
    (ha.comp measurable_snd).mul (h.rm b)
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := volume.restrict (Icc 0 T))
    (ν := volume) (f := fun t v => a v * rate κ f b t v) hf.aemeasurable).trans
    (lintegral_congr fun v => lintegral_const_mul' _ _ (hat v)))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [batches,frozen_eq ht.1,h.channel_eq hc ht.1 ha hat]

end Recover

end Matter
end

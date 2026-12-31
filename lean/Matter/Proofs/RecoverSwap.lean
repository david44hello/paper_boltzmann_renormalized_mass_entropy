-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverTrials
public import Matter.Proofs.PairSwap
public import Matter.Proofs.GeneralExchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

variable {a : V → ℝ≥0∞} {q q' : Triple → V}

theorem Solution.swap (h : Solution κ g J μ f) (t) (ha : Measurable a) (hq : Role q)
    (hex : ∀ v w σ, q ((w,v),oppositeDir σ) = q' ((v,w),σ)) :
    total κ f t a q' = total κ f t a q := by
  let A := fun v w σ => a (q ((v,w),σ)) * (W κ v w * (F f t v * F f t w))
  have hf : Measurable (F f t) := h.fm.of_uncurry_left
  have hm : Measurable (fun p : Triple => A p.1.1 p.1.2 p.2) :=
    (ha.comp hq.meas).mul (((W_meas κ).comp measurable_fst).mul ((hf.comp meas₁).mul (hf.comp meas₂)))
  refine Eq.trans ?_ (pairSwap_lintegral A hm)
  exact lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => by
    simp only [A,hex,W_same κ (norm_sub_rev w v),mul_comm (F f t w) (F f t v)]

theorem Solution.swap₁ (h : Solution κ g J μ f) (t) (ha : Measurable a) :
    total κ f t a v₂ = total κ f t a v₁ :=
  h.swap t ha role₁ (fun _ _ _ => rfl)

theorem Solution.swap₃ (h : Solution κ g J μ f) (t) (ha : Measurable a) :
    total κ f t a v₄ = total κ f t a v₃ := by
  apply h.swap t ha role₃
  intro v w σ
  simp only [v₃,v₄,left,right,oppositeDir,smul_neg,← sub_eq_add_neg,add_comm w v,
    norm_sub_rev w v]

theorem speed_eq (v w : V) (σ : Direction) :
    ‖left v w σ - right v w σ‖ = ‖v-w‖ := by
  have he : left v w σ - right v w σ = ‖v-w‖ • σ.val := by
    unfold left right
    module
  rw [he,norm_smul,sphere_radius,mul_one,Real.norm_eq_abs,abs_norm]

theorem Solution.outgoing (h : Solution κ g J μ f) (t) (ha : Measurable a) :
    total κ f t a v₃ = ∫⁻ v, ∫⁻ w, ∫⁻ σ, a v * piece κ f t true v w σ ∂angular := by
  let H := fun (v w x _ : V) => a x * (W κ v w * (F f t v * F f t w))
  have hf : Measurable (F f t) := h.fm.of_uncurry_left
  have hm : Measurable (fun p : Phase × Phase => H p.1.1 p.1.2 p.2.1 p.2.2) :=
    (ha.comp measurable_snd.fst).mul (((W_meas κ).comp measurable_fst).mul
      ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)))
  refine (unweighted_exchange H hm).trans ?_
  exact lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => by
    simp only [H,piece,W_same κ (speed_eq v w σ),↓reduceIte]

end Recover

end Matter
end

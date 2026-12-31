-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem rate_to_cut {Ω : Region} {B : Kernel} {F : Trajectory} {s t : ℝ}
    {ν : Measure Quad} {n : ℕ}
    (h : ∀ gain, Integrable (fun z => (eventRate B F gain z).toReal * cutLog n (F z.1 z.2))
        (timePhase Ω s t) ∧
      Integrable (fun p => productAt gain p * cutLog n p.1.1) ν ∧
      (∫ p, productAt gain p * cutLog n p.1.1 ∂ν) =
        ∫ z, (eventRate B F gain z).toReal * cutLog n (F z.1 z.2) ∂timePhase Ω s t) :
    (∫ p, momCut n p ∂ν) = cutD Ω B F s t n := by
  haveI : SFinite (phase Ω) := by
    cases Ω <;> simp only [phase, space] <;> infer_instance
  have hm : momCut n = fun p =>
      productAt false p * cutLog n p.1.1 -
        productAt true p * cutLog n p.1.1 := by
    funext p
    exact sub_mul (incoming p) (outgoing p) (cutLog n p.1.1)
  have hdiff : Integrable (fun z : SpaceTime =>
      (eventRate B F true z).toReal * cutLog n (F z.1 z.2) -
        (eventRate B F false z).toReal * cutLog n (F z.1 z.2))
      (timePhase Ω s t) :=
    (h true).1.sub (h false).1
  rw [hm, integral_sub (h false).2.1 (h true).2.1,
    (h false).2.2, (h true).2.2, ← neg_sub,
    ← integral_sub (h true).1 (h false).1]
  unfold timePhase at hdiff ⊢
  rw [integral_prod _ hdiff]
  simp only [cutD, Q, sub_mul, eventRate, cutLog]

end Matter
end

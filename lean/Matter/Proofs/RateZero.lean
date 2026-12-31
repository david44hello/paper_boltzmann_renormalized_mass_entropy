-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Transport
public import Matter.Proofs.SymmetricLaw
public import Matter.Proofs.RateLaw

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem q_rate_zero {Ω : Region} {γ T s t : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) (Icc 0 T) F)
    (hn : number Ω (grad γ b) F 0 T ≠ ⊤) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (qRate (grad γ b) F) (timePhase Ω s t) ∧
    (∫ z, qRate (grad γ b) F z ∂timePhase Ω s t) = 0 := by
  obtain ⟨ν,_,_,_,_,_,_,hν,hsy⟩ := symmetric_law hb sol hs ht
  have hpos := pair_law_positive hν (slice_nonnegative sol hs ht)
  have hi := incoming_integrable sol hs ht hn hν
  have ho := pair_symmetric_size hsy hi
  have he : (∫ p, outgoing p ∂ν) = ∫ p, incoming p ∂ν := by
    have hm : Measurable flipTime := by unfold flipTime; fun_prop
    have hi' : Measurable incoming := by unfold incoming; fun_prop
    exact (integral_map hm.aemeasurable hi'.aestronglyMeasurable).symm.trans
      (by rw [hsy.1])
  have law := rate_law sol hs ht hν
  obtain ⟨hF,hr⟩ := rate_measurable sol hs ht
  have hcap : ∀ r : ℝ, |(1:ℝ)| ≤ 1 := by simp
  have h₀ := rate_test_real law false hi
    (hpos.mono fun p h => mul_nonneg h.1 h.2.1)
    hF (hr false) (fun _ => 1) measurable_const 1 hcap
  have h₁ := rate_test_real law true ho
    (hpos.mono fun p h => mul_nonneg h.2.2.1 h.2.2.2)
    hF (hr true) (fun _ => 1) measurable_const 1 hcap
  simp only [mul_one, productAt, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
  have hq : qRate (grad γ b) F = fun z =>
      (eventRate (grad γ b) F true z).toReal - (eventRate (grad γ b) F false z).toReal := rfl
  rw [hq]
  refine ⟨h₁.1.sub h₀.1, ?_⟩
  rw [integral_sub h₁.1 h₀.1, ← h₁.2.2, ← h₀.2.2, he, sub_self]

theorem q_rate_test {Ω : Region} {γ T s t : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) (Icc 0 T) F)
    (hn : number Ω (grad γ b) F 0 T ≠ ⊤) (hs : 0 ≤ s) (ht : t ≤ T) (n : ℕ) :
    (∫ z, (cutLog n (F z.1 z.2) - n) * qRate (grad γ b) F z ∂timePhase Ω s t) =
      -cutD Ω (grad γ b) F s t n := by
  haveI : SFinite (phase Ω) := by cases Ω <;> simp only [phase, space] <;> infer_instance
  obtain ⟨hi,hz⟩ := q_rate_zero hb sol hn hs ht
  have hc : Measurable (cutLog n) := by unfold cutLog clip; fun_prop
  have hm : AEMeasurable (fun z => cutLog n (F z.1 z.2)) (timePhase Ω s t) :=
    hc.comp_aemeasurable (rate_measurable sol hs ht).1
  have hq : Integrable (fun z => qRate (grad γ b) F z * cutLog n (F z.1 z.2))
      (timePhase Ω s t) := by
    apply (hi.norm.mul_const (n:ℝ)).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (cutLog n _)]
    exact mul_le_mul_of_nonneg_left (cut_log_bound _ _) (norm_nonneg _)
  simp_rw [sub_mul, mul_comm (cutLog n _) (qRate _ _ _)]
  rw [integral_sub hq (hi.const_mul _), integral_const_mul, hz, mul_zero, sub_zero,
    cutD, neg_neg]
  exact integral_prod _ hq

end Matter
end

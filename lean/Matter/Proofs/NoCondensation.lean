-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.WeakEstimate
public import Matter.Proofs.WindowLimit
public import Matter.Proofs.Moments
public import Matter.Proofs.TroughLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Lemma 2.4(b) from the single-collision upper bound in 2.4(a). -/
theorem no_condensation {A : ℝ → ℝ} {a α : ℝ} {g : Gas} {J : ℝ → ℝ}
    {μ : ℝ → Measure V} (ha : OscHyp A a α) (windows : WindowBound A)
    (hi : Injection J) (h : WeakSource A g J μ) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → atom μ t ≤ atom μ s + J t - J s := by
  intro s t hs ht
  obtain ⟨C, χ, hc, hw⟩ := windows
  have wins := fun r hr => (hw r hr).1
  have hm := weak_mass_bound h hi t
  have hlim (u : ℝ) (hu : 0 ≤ u) := window_limit _ (h.finite u hu) χ wins
  rw [add_sub_assoc]
  refine trough_limit (D := (1/2:ℝ)*(t-s)*C*(mass g+J t)^2)
    ha (hlim t (hs.trans ht)) (hlim s hs) ?_
  intro r hr
  refine (window_change h hs ht hr.1 (wins r hr) hm hc
    (ha.positive r hr.1).le (hw r hr).2).trans_eq ?_
  ring

end Matter
end

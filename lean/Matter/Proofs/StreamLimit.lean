-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem stream_limit {T : ℝ} {Ω : Region} {H K : SpaceTime → ℝ}
    {φ ψ : ℕ → State} {C : ℝ} (hi : Integrable H (timePhase Ω 0 T))
    (hk : Integrable K (timePhase Ω 0 T))
    (hm : ∀ n, Measurable (φ n) ∧ Measurable (ψ n))
    (hb : ∀ n p, |φ n p| ≤ 1 ∧ |ψ n p| ≤ C)
    (hl : ∀ p, ∀ᶠ n in atTop, φ n p = 1 ∧ ψ n p = 0)
    (he : ∀ n, (∫ z, H z * φ n z.2 + K z * ψ n z.2 ∂timePhase Ω 0 T) = 0) :
    (∫ z, H z ∂timePhase Ω 0 T) = 0 := by
  have hlim : Tendsto
      (fun n : ℕ => ∫ z, H z * φ n z.2 + K z * ψ n z.2 ∂timePhase Ω 0 T)
      atTop (𝓝 (∫ z, H z ∂timePhase Ω 0 T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z : SpaceTime => |H z| + |K z| * C) ?_ ?_ ?_ ?_
    · intro n
      have h1 : AEStronglyMeasurable (fun z : SpaceTime => φ n z.2) (timePhase Ω 0 T) :=
        ((hm n).1.comp measurable_snd).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun z : SpaceTime => ψ n z.2) (timePhase Ω 0 T) :=
        ((hm n).2.comp measurable_snd).aestronglyMeasurable
      exact (hi.aestronglyMeasurable.mul h1).add (hk.aestronglyMeasurable.mul h2)
    · exact hi.abs.add (hk.abs.mul_const C)
    · intro n
      refine Eventually.of_forall (fun z => ?_)
      show ‖H z * φ n z.2 + K z * ψ n z.2‖ ≤ |H z| + |K z| * C
      have h1 : ‖H z * φ n z.2‖ ≤ |H z| := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb n z.2).1
      have h2 : ‖K z * ψ n z.2‖ ≤ |K z| * C := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb n z.2).2 (abs_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · refine Eventually.of_forall (fun z => ?_)
      refine Tendsto.congr' ?_ (tendsto_const_nhds (x := H z))
      filter_upwards [hl z.2] with n hn
      show H z = H z * φ n z.2 + K z * ψ n z.2
      rw [hn.1, hn.2]
      ring
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr (fun n => (he n).symm))
end Matter
end

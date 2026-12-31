-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LocalRates

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem constant_test : RadialTest (fun _ => (1:ℝ)) := by
  refine ⟨fun _ _ _ => rfl, contDiff_const, 1, ?_⟩
  intro v
  have h₁ : iteratedFDeriv ℝ 1 (fun _ : V => (1 : ℝ)) = fun _ => 0 := by
    funext x
    ext m
    simp [iteratedFDeriv_one_apply]
  have h₂ : iteratedFDeriv ℝ 2 (fun _ : V => (1 : ℝ)) v = 0 := by
    ext m
    rw [iteratedFDeriv_succ_apply_left, h₁]
    simp
  simp [h₂]

theorem weak_mass {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) {t : ℝ} (ht : 0 ≤ t) :
    (μ t).real univ = mass g + J t := by
  have hk : ∀ v w : V, kernelTest A (fun _ => (1 : ℝ)) v w = 0 := by
    intro v w
    unfold kernelTest
    split
    · rfl
    · rw [integral_const]
      simp [Measure.real, angular_univ]
  have hr : ∀ s : ℝ, weakRate A (fun _ => (1 : ℝ)) (μ s) = 0 := by
    intro s
    simp [weakRate, hk]
  simpa [integral_const, hr, mass] using (h.balance _ constant_test t ht).2

theorem initial_atom {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) : atom μ 0 = 0 := by
  have hac : law g ≪ (volume : Measure V) := by
    unfold law
    apply withDensity_absolutelyContinuous
  have hz : law g {(0 : V)} = 0 := hac (by simp)
  change ((μ 0) {(0 : V)}).toReal = 0
  rw [h.initial, hz, ENNReal.toReal_zero]

end Matter
end

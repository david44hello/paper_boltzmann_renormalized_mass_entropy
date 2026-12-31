-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.WeakMass
public import Matter.Proofs.DensityLaw

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The weak balance, initial data, and energy of the measure solution
give all the moment statements after recovery of a density. -/
theorem creation_of_density {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (hi : Initial g) (h : WeakSource A g J μ)
    (f : Flow) (hs : HomSolution (fun v w _ => A ‖v-w‖) (Ici 0) f)
    (hf : f 0 =ᵐ[volume] g) (hμ : ∀ t ≥ 0, radial (f t) ∧ μ t = law (f t)) :
    Creation (fun v w _ => A ‖v-w‖) g J f ∧ AtRest A g J f := by
  refine ⟨⟨hs, hf, ?_⟩, source_of_law h fun t ht => (hμ t ht).2⟩
  intro t ht
  obtain ⟨hr, hd⟩ := hμ t ht
  have hm := weak_mass h ht
  have he := h.energy_eq t ht
  rw [hd, law_mass _ (hs.integrable t ht) (hs.nonneg t ht)] at hm
  rw [hd] at he
  have hen : 0 ≤ energy g := by
    apply integral_nonneg_of_ae
    filter_upwards [hi.1] with v hv
    exact mul_nonneg (sq_nonneg _) hv
  exact ⟨hr, hm, law_energy _ (hs.integrable t ht) (hs.nonneg t ht) hen he⟩

theorem weak_mass_bound {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) (hinj : Injection J) (T : ℝ) :
    ∀ t ∈ Icc 0 T, (μ t).real univ ≤ mass g + J T := by
  intro t ht
  rw [weak_mass h ht.1]
  exact add_le_add le_rfl (hinj.2.1 ht.1 (ht.1.trans ht.2) ht.2)

end Matter
end

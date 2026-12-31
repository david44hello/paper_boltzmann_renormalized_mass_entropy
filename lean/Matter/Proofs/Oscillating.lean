-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.NoCondensation
public import Matter.Proofs.SourceContinuity
public import Matter.Proofs.EnergyPositive
public import Matter.Proofs.AtomEnd
public import Matter.Proofs.Persistent
public import Matter.Proofs.GrowthStep
public import Matter.Proofs.ApproxExist
public import Matter.Proofs.RecoverEquation

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Proposition 2.5 from the growth-test construction, using the
small-ball and persistent-atom estimates of Lemma 2.4. -/
theorem no_source_atom {A : ℝ → ℝ} {a α : ℝ} {g : Gas} {J : ℝ → ℝ}
    {μ : ℝ → Measure V} (ha : OscHyp A a α)
    (hg : Initial g) (hJ : Injection J) (hw : WeakSource A g J μ)
    (step : GrowthStep A α μ) :
    ∀ t ≥ 0, atom μ t = 0 := by
  have windows := window_bound ha
  have hc := persistent_cost ha hJ hw
  have inc := no_condensation ha windows hJ hw
  obtain ⟨_, χ, _, hχ⟩ := windows
  exact atom_end hw hJ ha.band.1 inc hc (fun _ ht => weak_uniform_fast hw hg hJ ht)
    (thin_shell hw χ fun r hr => (hχ r hr).1) step

/-- The construction gives the source location as well as the mass and
energy formulas. The weak measure source has a jointly measurable
radial density satisfying the renormalized equation. -/
theorem oscillating_at_rest
    (g : Gas) (J : ℝ → ℝ) (hg : Initial g) (hj : Injection J) :
    ∃ f, Creation oscillating g J f ∧ AtRest osc g J f := by
  obtain ⟨μ, hw⟩ := Approx.exists_source hg hj
  have hat := no_source_atom oscillating_hyp hg hj hw (Growth.growth hj hw)
  have hs : Recover.Family Recover.oscillatingModel g J μ :=
    Recover.family_of_weak hg hj hw hat
  obtain ⟨f,hf⟩ := Recover.exists_solution hs
  exact ⟨f, creation_of_density hg hw f (hf.hom hj.1) hf.start
    (fun t ht => ⟨hf.rad t,(hf.eq t ht).symm⟩)⟩

theorem theorem_1_2 : OscCreation := by
  intro g J hg hj
  obtain ⟨f, hf, _⟩ := oscillating_at_rest g J hg hj
  exact ⟨f, hf⟩

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LargeEntropy
public import Matter.Proofs.LocalEntropy
public import Matter.Proofs.Implications

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Apply the pointwise form of the crossing estimate in the finite
production case. Infinite production gives the extended inequality directly. -/
theorem rate_of_crossing (cost : LargeDensityEstimate) (crossing : LocalCrossing) :
    RateTheorem := by
  intro M E hM hE
  obtain ⟨C, hc, hb⟩ := crossing M E hM hE
  refine ⟨C, hc, ?_⟩
  intro F T ht sol hm he
  by_cases hd : totalD circle hard F 0 T = ⊤
  · rw [hd, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  · exact hb F T ht sol hm he hd (finite_local_from_D (point_from_large cost) sol ⟨E, he⟩ hd)

/-- Both parts of Theorem 1.11. The localized crossing estimate is stronger
than the printed hypothesis in Q, Proposition 9.3. -/
theorem theorem_1_11 (cost : LargeDensityEstimate) (crossing : LocalCrossing)
    (entropy : EntropyTheorem) : RateTheorem ∧ Equivalence :=
  let rate := rate_of_crossing cost crossing
  ⟨rate, equivalence_of_rate_entropy rate entropy⟩

end Matter
end

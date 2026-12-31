-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.HBalance
public import Matter.Proofs.MassBound
public import Matter.Proofs.SteadyEnergy

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The equivalences of Theorem 1.11(ii) follow from the rate bound of (i)
and Theorem 1.8. Both inputs are results of this paper. -/
theorem equivalence_of_rate_entropy (rate : RateTheorem) (entropy : EntropyTheorem) :
    Equivalence := by
  intro F T ht sol he ha
  have ab : HInequality F T → totalD circle hard F 0 T ≠ ⊤ := by
    intro hin
    have hbot : H circle (F T) ≠ ⊥ := by
      unfold H extendedH
      split <;> simp
    have htop : H circle (F 0) ≠ ⊤ := by
      unfold H extendedH
      rw [ite_eq_left ha.2.2.1]
      simp
    exact (entropy_finite_of_le hbot htop (hin T ⟨ht, le_rfl⟩)).2
  have bc : totalD circle hard F 0 T ≠ ⊤ → number circle hard F 0 T ≠ ⊤ := by
    intro hd
    obtain ⟨M, hM, hm⟩ := sol.bounded_mass
    obtain ⟨E, bound⟩ := he
    obtain ⟨C, _, hC⟩ := rate M (max E 0) hM (le_max_right _ _)
    refine ne_top_of_le_ne_top ?_ (hC F T ht sol hm fun t h =>
      (bound t h).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.ofReal_ne_top⟩, hd⟩)
  have cd : number circle hard F 0 T ≠ ⊤ → HIdentity circle hard F T := by
    intro hn
    exact (entropy circle 1 (fun _ => 1) F T (by norm_num [valid, circle]) one_cutoff
      ht sol he hn ha.2.2.2).2.2.1
  have da : HIdentity circle hard F T → HInequality F T :=
    fun hid t h => (hid 0 t le_rfl h.1 h.2).le
  exact ⟨⟨ab, da ∘ cd ∘ bc⟩, ⟨bc, ab ∘ da ∘ cd⟩, ⟨cd, bc ∘ ab ∘ da⟩⟩

theorem steady_repeats {F : Trajectory} (h : Steady F) (P : ℝ) : Repeats F P :=
  fun t => (h (t+P)).trans (h t).symm

/-- The rigidity conclusion in one space dimension, once the unit-time count
and the classification in Theorem 1.9 have been established. -/
theorem one_of_count (per : PeriodicTheorem)
    (count : ∀ F, Solution circle hard univ F → Steady F →
      totalEnergy circle (F 0) ≠ ⊤ → number circle hard F 0 1 ≠ ⊤) : OneVariable := by
  intro F sol hs he
  have hn := count F sol hs he
  exact ⟨hn, per circle 1 (fun _ => 1) F 1 (by norm_num [valid, circle]) one_cutoff
    sol (uniform_of_steady hs he) zero_lt_one (steady_repeats hs 1) hn⟩

/-- Rigidity from the collision estimate in Corollary 7.1 and Theorem 1.9. -/
theorem cubic_of_count (per : PeriodicTheorem)
    (count : ∀ (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory),
      valid (.box d) → 0 ≤ γ → γ ≤ 1 → AngularCutoff b →
      Solution (.box d) (grad γ b) univ F → Steady F → totalEnergy (.box d) (F 0) ≠ ⊤ →
      MemLp (fun x => mass (slice (F 0) x)) 3 (space (.box d)) →
      number (.box d) (grad γ b) F 0 1 ≠ ⊤) : CubicDensity := by
  intro d γ b F hv h0 h1 hb sol hs he hρ
  exact per (.box d) γ b F 1 hv hb sol (uniform_of_steady hs he) zero_lt_one
    (steady_repeats hs 1) (count d γ b F hv h0 h1 hb sol hs he hρ)
end Matter
end

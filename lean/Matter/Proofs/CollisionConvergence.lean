-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.EntropyInputs
public import Matter.Proofs.SymmetricLaw
public import Matter.Proofs.RateLaw
public import Matter.Proofs.SymLimit
public import Matter.Proofs.LimitQuarter

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The good-pair bound is uniform across slices of the trajectory. -/
theorem cross_integrable (good : GoodBound)
    {Ω : Region} {γ s t : ℝ} {b : ℝ → ℝ} {G : Trajectory} {ν : Measure Quad}
    (hb : Measurable b) (hg : Measurable (Function.uncurry G))
    (hgp : ∀ u p, 0 ≤ G u p) (hν : PairLaw Ω (grad γ b) G s t ν)
    (hp : ∀ᵐ p ∂ν, admissiblePair p) (hi : Integrable incoming ν) :
    Integrable crossTerm ν := by
  obtain ⟨C, _, hC⟩ := good γ
  have hc : Measurable (fun p => ENNReal.ofReal (crossTerm p)) :=
    crossTerm_measurable.ennreal_ofReal
  have hm : Measurable (fun p => ENNReal.ofReal (incoming p)) := by
    unfold incoming
    fun_prop
  have hle : (∫⁻ p, ENNReal.ofReal (crossTerm p) ∂ν) ≤
      ENNReal.ofReal C * ∫⁻ p, ENNReal.ofReal (incoming p) ∂ν := by
    rw [hν _ hc, hν _ hm]
    unfold totalObs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro u
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    exact hC b (slice (G u) x) hb
      (hg.comp (show Measurable (fun v : V => (u,x,v)) by fun_prop))
      (fun v => hgp u (x,v))
  refine real_integrable_of_count crossTerm_measurable ?_
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hle)
  · filter_upwards [hp] with p ⟨hx,hy,hu,hv⟩
    unfold crossTerm
    exact le_min (by positivity) (by positivity)
  · rw [← ofReal_integral_eq_lintegral_ofReal hi
      (hp.mono fun p h => mul_nonneg h.1 h.2.1)]
    exact ENNReal.ofReal_ne_top

/-- Proposition 6.4 for the logarithms clipped at exp(±n). This covers
the infinite limit and requires no entropy or position moment. -/
theorem limit_of_good (good : GoodBound) : LimitStep := by
  intro Ω γ b F T _ hb _ sol _ hn s t hs _ ht
  obtain ⟨ν,c,G,hc,hG,hGp,hνG,hν,hsy⟩ := symmetric_law hb sol hs ht
  have hp := pair_law_positive hν (slice_nonnegative sol hs ht)
  have hi := incoming_integrable sol hs ht hn hν
  have hcross := cross_integrable good hc hG hGp hνG hp hi
  have hconv := sym_limit hp hi hsy hcross
  have heq (n : ℕ) : (∫ p, symCut n p ∂ν) = 4 * cutD Ω (grad γ b) F s t n := by
    rw [sym_integral hsy n (mom_integrable n hp hi (pair_symmetric_size hsy hi)),
      pair_cutD sol hs ht hν hsy hi n]
  simp_rw [heq] at hconv
  rw [← pair_total_diss hν symD_measurable]
  exact limit_quarter hconv

end Matter
end

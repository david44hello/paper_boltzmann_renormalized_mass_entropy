-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.PairClipEstimate
public import Matter.Proofs.PairClipLimit
public import Matter.Proofs.PairClipSize
public import Matter.Proofs.FatouInfinity
public import Matter.Proofs.DominatedSym
public import Matter.Proofs.PairIntegrals
public import Matter.Proofs.PairMomSize

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem diss_flip (x y : ℝ) : diss x y = diss y x := by
  by_cases he : x = y
  · rw [he]
  by_cases hz : x = 0 ∨ y = 0
  · simp [diss, he, (Ne.symm he), hz, hz.symm]
  obtain ⟨hx, hy⟩ := not_or.mp hz
  simp only [diss, ite_eq_right he, ite_eq_right (Ne.symm he), ite_eq_right hz,
    ite_eq_right (not_or.mpr ⟨hy,hx⟩), Real.log_div hx hy, Real.log_div hy hx]
  congr 1
  ring

private theorem ordered_cut_bounds (n : ℕ) (p : Quad) (hp : admissiblePair p)
    (ho : outgoing p ≤ incoming p) :
    -crossTerm p ≤ symCut n p ∧
    (symD p ≠ ⊤ → symCut n p ≤ (symD p).toReal + crossTerm p) := by
  obtain ⟨hx, hy, hu, hv⟩ := hp
  have h₁ := oriented_log_bound n hx hy hu hv ho
  have h₂ := oriented_log_bound n hx hy hv hu (by unfold outgoing at ho; rwa [mul_comm])
  have hswap : pairLog n (p.2.2,p.2.1) = pairLog n p.2 := by
    simp [pairLog, mul_comm]
  dsimp only at h₁ h₂
  rw [hswap, mul_comm p.2.2 p.2.1] at h₂
  unfold crossTerm symD symCut
  rcases le_total (p.1.1*p.2.1 + p.1.2*p.2.2) (p.1.1*p.2.2 + p.1.2*p.2.1) with h | h
  · rw [min_eq_left h]
    simpa only [add_comm] using h₂
  · rw [min_eq_right h]
    simpa only [add_comm] using h₁

theorem cut_bounds (n : ℕ) (p : Quad) (hp : admissiblePair p) :
    -crossTerm p ≤ symCut n p ∧
    (symD p ≠ ⊤ → |symCut n p| ≤ (symD p).toReal + crossTerm p) := by
  have h : -crossTerm p ≤ symCut n p ∧
      (symD p ≠ ⊤ → symCut n p ≤ (symD p).toReal + crossTerm p) := by
    rcases le_total (outgoing p) (incoming p) with ho|ho
    · exact ordered_cut_bounds n p hp ho
    have hf := ordered_cut_bounds n (flipTime p)
      ⟨hp.2.2.1,hp.2.2.2,hp.1,hp.2.1⟩ ho
    have hD : symD (flipTime p) = symD p := diss_flip _ _
    have hC : crossTerm (flipTime p) = crossTerm p := by
      simp [crossTerm, flipTime, mul_comm, add_comm]
    have hS : symCut n (flipTime p) = symCut n p := by
      simp only [symCut, flipTime]
      ring
    rwa [hD, hC, hS] at hf
  have hpos : 0 ≤ (symD p).toReal := ENNReal.toReal_nonneg
  exact ⟨h.1, fun hd => abs_le.mpr ⟨by linarith only [h.1, hpos], h.2 hd⟩⟩

/-- Symmetrizing the integral before passing to the limit gives a single
integrable lower error and an upper error of the same size. -/
theorem sym_limit {ν : Measure Quad} (hp : ∀ᵐ p ∂ν, admissiblePair p)
    (hi : Integrable incoming ν) (hs : PairSymmetry ν)
    (hc : Integrable crossTerm ν) :
    Tendsto (fun n => (↑(∫ p, symCut n p ∂ν) : EReal)) atTop
      (𝓝 (↑(∫⁻ p, symD p ∂ν) : EReal)) := by
  have ho := pair_symmetric_size hs hi
  have hi' (n : ℕ) : Integrable (symCut n) ν := by
    apply ((hi.add ho).const_mul (4*(n:ℝ))).mono' (symCut_measurable n).aestronglyMeasurable
    filter_upwards [hp] with p h
    rw [Real.norm_eq_abs]
    exact cut_pair_size n p h
  have hlim := hp.mono (fun p h => pair_limit p h)
  by_cases hd : (∫⁻ p, symD p ∂ν) = ⊤
  · rw [hd, EReal.coe_ennreal_top]
    refine diverge_sym ν symCut symD crossTerm hi' hc ?_
      (fun n => hp.mono fun p h => (cut_bounds n p h).1) hlim hd
    filter_upwards [hp] with p ⟨hx, hy, hu, hv⟩
    unfold crossTerm
    exact le_min (by positivity) (by positivity)
  exact converge_sym ν symCut symD crossTerm hi' hc symD_measurable.aemeasurable
    (fun n => hp.mono fun p h => (cut_bounds n p h).2) hlim hd

end Matter
end

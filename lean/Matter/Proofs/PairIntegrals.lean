-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairLaw
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem pairLog_eq_add_cutLog (n : ℕ) (p : ℝ × ℝ) :
    pairLog n p = cutLog n p.1 + cutLog n p.2 := by
  have hpos (x : ℝ) :
      0 < clip (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) x := by
    unfold clip
    exact lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  exact Real.log_mul (hpos p.1).ne' (hpos p.2).ne'

private theorem symCut_eq_sum (n : ℕ) :
    symCut n = fun p =>
      (momCut n p + momCut n (flipTime p)) +
      (momCut n (flipParticles p) + momCut n (flipTime (flipParticles p))) := by
  funext p
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [symCut, pairLog_eq_add_cutLog, momCut, incoming, outgoing,
    flipTime, flipParticles, Prod.swap]
  ring

private theorem integral_add_flip {ν : Measure Quad} {T : Quad → Quad}
    (hT : Measurable T) (hm : Measure.map T ν = ν)
    {f : Quad → ℝ} (hf : Integrable f ν) :
    Integrable (fun p => f p + f (T p)) ν ∧
      (∫ p, f p + f (T p) ∂ν) = 2 * (∫ p, f p ∂ν) := by
  have hmap : Integrable f (Measure.map T ν) := by
    rw [hm]
    exact hf
  have hcomp : Integrable (fun p => f (T p)) ν :=
    (integrable_map_measure hmap.aestronglyMeasurable hT.aemeasurable).mp hmap
  have heq := integral_map hT.aemeasurable hmap.aestronglyMeasurable
  rw [hm] at heq
  refine ⟨hf.add hcomp, ?_⟩
  rw [integral_add hf hcomp, ← heq, two_mul]

theorem sym_integral {ν : Measure Quad} (h : PairSymmetry ν) (n : ℕ)
    (hi : Integrable (momCut n) ν) :
    (∫ p, symCut n p ∂ν) = 4 * (∫ p, momCut n p ∂ν) := by
  have ht : Measurable flipTime := by
    unfold flipTime
    fun_prop
  have hp : Measurable flipParticles := by
    change Measurable (fun p : Quad => ((p.1.2, p.1.1), (p.2.2, p.2.1)))
    fun_prop
  obtain ⟨hit, het⟩ := integral_add_flip ht h.1 hi
  obtain ⟨_, hep⟩ := integral_add_flip hp h.2 hit
  rw [symCut_eq_sum, hep, het]
  ring

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma contDiff_one_differentiable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ smoothOrder f) : Differentiable ℝ f := by
  have hle : (1 : WithTop ℕ∞) ≤ smoothOrder := by
    rw [← WithTop.coe_one]
    exact WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiff ℝ 1 f := hf.of_le hle
  exact h1.differentiable <| by
    first
    | exact le_rfl
    | (intro h; rw [← WithTop.coe_one, ← WithTop.coe_zero] at h; exact not_le.mpr (zero_lt_one : (0 : ℕ∞) < 1) (WithTop.coe_le_coe.mp h.le))

private lemma clm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → V →L[ℝ] ℝ) (v : V) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

theorem tile_gradient {x : V} (hd : ContDiff ℝ smoothOrder tile)
    (he : ∀ᶠ y in 𝓝 x, ∑ k : Brick, tile (y + move k) = 1) (v : V) :
    (∑ k : Brick, fderiv ℝ tile (x + move k) v) = 0 := by
  have hf (k : Brick) :
      HasFDerivAt (fun y : V => tile (y + move k)) (fderiv ℝ tile (x + move k)) x := by
    have h := (contDiff_one_differentiable hd (x + move k)).hasFDerivAt
    simpa [Function.comp_def] using h.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (move k))
  have hsum : HasFDerivAt (fun y : V => ∑ k : Brick, tile (y + move k))
      (∑ k : Brick, fderiv ℝ tile (x + move k)) x := HasFDerivAt.fun_sum fun k _ => hf k
  have hzero : HasFDerivAt (fun y : V => ∑ k : Brick, tile (y + move k)) (0 : V →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he
  rw [← clm_sum_apply, hsum.unique hzero]
  rfl

theorem separated_stream {w χ : Gas} (hw : ContDiff ℝ smoothOrder w)
    (hc : ContDiff ℝ smoothOrder χ) (p : Phase) :
    stream (separableTest w χ) p = fderiv ℝ w p.1 p.2 * χ p.2 := by
  have hwp : HasFDerivAt w (fderiv ℝ w p.1) p.1 :=
    (contDiff_one_differentiable hw p.1).hasFDerivAt
  have hcp : HasFDerivAt χ (fderiv ℝ χ p.2) p.2 :=
    (contDiff_one_differentiable hc p.2).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Phase => w q.1)
      ((fderiv ℝ w p.1).comp (ContinuousLinearMap.fst ℝ V V)) p := by
    simpa [Function.comp_def] using hwp.comp p (ContinuousLinearMap.fst ℝ V V).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Phase => χ q.2)
      ((fderiv ℝ χ p.2).comp (ContinuousLinearMap.snd ℝ V V)) p := by
    simpa [Function.comp_def] using hcp.comp p (ContinuousLinearMap.snd ℝ V V).hasFDerivAt
  have hmul := h1.mul h2
  have h := congr_arg (fun L : Phase →L[ℝ] ℝ => L (p.2, 0)) hmul.fderiv
  refine h.trans ?_
  simp <;> ring
end Matter
end

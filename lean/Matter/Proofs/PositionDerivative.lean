-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem position_deriv {w : Gas} (hw : ContDiff ℝ smoothOrder w)
    (hc : HasCompactSupport w) :
    ContDiff ℝ smoothOrder (posWeight w) ∧ HasCompactSupport (posWeight w) ∧
    ∀ x v : V, fderiv ℝ (posWeight w) x v =
      2 * inner ℝ x v * (w x)^2 + ‖x‖^2 * (2 * w x * fderiv ℝ w x v) := by
  have hd : ContDiff ℝ smoothOrder (fun x : V => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  refine ⟨hd.mul (hw.pow 2), ?_, ?_⟩
  · refine IsCompact.of_isClosed_subset hc isClosed_closure (closure_minimal ?_ isClosed_closure)
    intro x hx
    exact subset_closure fun h0 => hx (by simp [posWeight,h0])
  · intro x v
    have h := (hw.differentiable (by simp [smoothOrder]) x).hasFDerivAt
    have hd' := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul (h.mul h)).fderiv
    have he : posWeight w = (fun x : V => ‖x‖ ^ 2) * (w * w) := by
      ext z; simp [posWeight,sq]
    rw [he]
    refine (congrArg (fun L : V →L[ℝ] ℝ => L v) hd').trans ?_
    simp [two_smul, sq]
    ring
end Matter
end

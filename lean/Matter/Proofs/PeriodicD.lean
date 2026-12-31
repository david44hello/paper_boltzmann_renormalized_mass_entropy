-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Clip
public import Matter.Regularization
public import Matter.EntropyInputs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem period_zero {Ω : Region} {B : Kernel} {F : Trajectory} {P : ℝ}
    (hp : 0 < P) (hr : Repeats F P)
    (bal : CutBalance Ω B F P) (lim : CollisionLimit Ω B F P) :
    totalD Ω B F 0 P = 0 := by
  have hphase : phase Ω ≤ (volume : Measure Phase) := by
    cases Ω with
    | whole => exact le_rfl
    | box d =>
      change (volume.restrict cube).prod (volume : Measure V) ≤
        (volume : Measure V).prod (volume : Measure V)
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hrep : F P =ᵐ[volume] F 0 := by
    simpa only [zero_add] using hr 0
  have hrep' : F P =ᵐ[phase Ω] F 0 :=
    hrep.filter_mono (ae_mono hphase)
  have hcut (n : ℕ) : cutH Ω n (F P) = cutH Ω n (F 0) := by
    unfold cutH
    apply integral_congr_ae
    filter_upwards [hrep'] with p h
    exact congrArg (etaPrim n) h
  have hzero (n : ℕ) : cutD Ω B F 0 P n = 0 := by
    rw [← bal 0 P le_rfl hp.le le_rfl n, hcut n, sub_self]
  have hz : Tendsto (fun n => (cutD Ω B F 0 P n : EReal)) atTop (𝓝 0) := by
    simp only [hzero, EReal.coe_zero]
    exact tendsto_const_nhds
  have h := tendsto_nhds_unique (lim 0 P le_rfl hp.le le_rfl) hz
  simpa using congrArg EReal.toENNReal h
end Matter
end

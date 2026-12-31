-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip
public import Matter.Proofs.RampDerivative
public import Matter.Proofs.TimeCutTest

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem tile1_zero {x : ℝ} (h : x ≤ -(3/4) ∨ 3/4 ≤ x) : tile1 x = 0 := by
  unfold tile1
  rcases h with h | h
  · have h1 : ramp (1/4) (1/2) (x+1) = 0 :=
      ramp_eq_zero (by norm_num) (by linarith)
    have h2 : ramp (1/4) (1/2) x = 0 :=
      ramp_eq_zero (by norm_num) (by linarith)
    rw [h1, h2, sub_self]
  · have h1 : ramp (1/4) (1/2) (x+1) = 1 :=
      ramp_eq_one (by norm_num) (by linarith)
    have h2 : ramp (1/4) (1/2) x = 1 :=
      ramp_eq_one (by norm_num) (by linarith)
    rw [h1, h2, sub_self]

private theorem tile1_smooth : ContDiff ℝ smoothOrder tile1 := by
  have hs : ContDiff ℝ smoothOrder (fun x : ℝ => x + 1) := by
    first
      | exact contDiff_id.add contDiff_const
      | fun_prop
  have h1 : ContDiff ℝ smoothOrder (fun x : ℝ => ramp (1/4) (1/2) (x+1)) :=
    (ramp_smooth (1/4) (1/2)).comp hs
  have h : tile1 = fun x : ℝ => ramp (1/4) (1/2) (x+1) - ramp (1/4) (1/2) x := rfl
  rw [h]
  exact h1.sub (ramp_smooth (1/4) (1/2))

private theorem coord_smooth (i : Fin 3) :
    ContDiff ℝ smoothOrder (fun x : V => x i) := by
  first
    | exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff
    | exact contDiff_euclidean.mp contDiff_id i
    | fun_prop

private theorem tile_zero_of_coord (x : V) (i : Fin 3)
    (h : x i ≤ -(3/4) ∨ 3/4 ≤ x i) : tile x = 0 := by
  unfold tile
  exact Finset.prod_eq_zero (Finset.mem_univ i) (tile1_zero h)

private theorem tile_contDiff : ContDiff ℝ smoothOrder tile := by
  have c : ∀ i : Fin 3, ContDiff ℝ smoothOrder (fun x : V => tile1 (x i)) :=
    fun i => tile1_smooth.comp (coord_smooth i)
  have h : tile = fun x : V => tile1 (x 0) * tile1 (x 1) * tile1 (x 2) := by
    funext x
    unfold tile
    exact Fin.prod_univ_three _
  rw [h]
  exact ((c 0).mul (c 1)).mul (c 2)

private theorem tile_zero_of_far (x : V) (hx : x ∉ Metric.closedBall (0 : V) 3) :
    tile x = 0 := by
  by_contra hne
  apply hx
  have s : ∀ i : Fin 3, (x i)^2 ≤ 1 := by
    intro i
    have h1 : -1 ≤ x i := by
      by_contra hi
      have hi' := not_le.mp hi
      exact hne (tile_zero_of_coord x i (Or.inl (by linarith)))
    have h2 : x i ≤ 1 := by
      by_contra hi
      have hi' := not_le.mp hi
      exact hne (tile_zero_of_coord x i (Or.inr (by linarith)))
    have h3 : 0 ≤ 1 + x i := by linarith
    have h4 : 0 ≤ 1 - x i := by linarith
    nlinarith [mul_nonneg h3 h4]
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have s0 := s 0
  have s1 := s 1
  have s2 := s 2
  norm_num
  linarith

theorem tile_smooth : ContDiff ℝ smoothOrder tile ∧ HasCompactSupport tile := by
  refine ⟨tile_contDiff, ?_⟩
  exact HasCompactSupport.intro (isCompact_closedBall (0 : V) 3) tile_zero_of_far

theorem tile_vanishes (x : V) (hx : x ∉ bigBox) :
    tile x = 0 ∧ fderiv ℝ tile x = 0 := by
  have hex : ∃ i : Fin 3, x i < -(3/4) ∨ 3/4 < x i := by
    by_contra hcon
    apply hx
    show ∀ i : Fin 3, x i ∈ Ico (-1:ℝ) 1
    intro i
    refine Set.mem_Ico.mpr ⟨?_, ?_⟩
    · by_contra h
      have h' := not_le.mp h
      exact hcon ⟨i, Or.inl (by linarith)⟩
    · by_contra h
      have h' := not_lt.mp h
      exact hcon ⟨i, Or.inr (by linarith)⟩
  obtain ⟨i, hi⟩ := hex
  have hc : Continuous (fun y : V => y i) := (coord_smooth i).continuous
  have he : tile =ᶠ[𝓝 x] (fun _ : V => (0:ℝ)) := by
    rcases hi with hi | hi
    · have ho : IsOpen {y : V | y i < -(3/4)} := isOpen_lt hc continuous_const
      have hs : {y : V | y i < -(3/4)} ∈ 𝓝 x := ho.mem_nhds hi
      filter_upwards [hs] with y hy
      have hy' : y i < -(3/4) := hy
      exact tile_zero_of_coord y i (Or.inl hy'.le)
    · have ho : IsOpen {y : V | 3/4 < y i} := isOpen_lt continuous_const hc
      have hs : {y : V | 3/4 < y i} ∈ 𝓝 x := ho.mem_nhds hi
      filter_upwards [hs] with y hy
      have hy' : 3/4 < y i := hy
      exact tile_zero_of_coord y i (Or.inr hy'.le)
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [he.fderiv_eq]
  simp
end Matter
end

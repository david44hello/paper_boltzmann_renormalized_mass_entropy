-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem repeat_reduce {P : ℝ} {F : Trajectory} (hp : 0 < P) (hr : Repeats F P)
    {g : State} (h : ∀ t ∈ Icc 0 P, F t =ᵐ[volume] g) :
    ∀ t, F t =ᵐ[volume] g := by
  have aux (k : ℤ) (s : ℝ) : F (s + k*P) =ᵐ[volume] F s := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show s + (↑(↑k+1 : ℤ) : ℝ)*P = s + (↑(↑k : ℤ) : ℝ)*P + P by push_cast; ring]
      exact (hr _).trans ih
    | pred k ih =>
      have eq : s + (↑(-↑k-1 : ℤ) : ℝ)*P + P = s + (↑(-↑k : ℤ) : ℝ)*P := by
        push_cast
        ring
      have hh := hr (s + (↑(-↑k-1 : ℤ) : ℝ)*P)
      rw [eq] at hh
      exact hh.symm.trans ih
  intro t
  let k := ⌊t/P⌋
  have hk : (k:ℝ)*P ≤ t := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hj : t < ((k:ℝ)+1)*P := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have ht := aux k (t-k*P)
  rw [sub_add_cancel] at ht
  exact ht.trans (h _ ⟨sub_nonneg.mpr hk,by linarith⟩)
end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxGrid

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

private theorem grid_cell {h : ℝ} (hh : 0 < h) (i : ℕ) (F : ℕ → ℝ) :
    IntervalIntegrable (fun t => F (index h t)) volume ((i:ℝ)*h) (((i:ℝ)+1)*h) ∧
    (∫ t in ((i:ℝ)*h)..(((i:ℝ)+1)*h), F (index h t)) = h * F i := by
  have hl : (i:ℝ)*h ≤ ((i:ℝ)+1)*h := by linarith
  let S := Ico ((i:ℝ)*h) (((i:ℝ)+1)*h)
  have he : EqOn (fun _ => F i) (fun t => F (index h t)) S := by
    intro t ht
    exact congrArg F (index_cell hh ht).symm
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl,IntegrableOn,
      ← restrict_Ico_eq_restrict_Icc]
    exact IntegrableOn.congr_fun (integrableOn_const (by finiteness)) he measurableSet_Ico
  · rw [intervalIntegral.integral_of_le hl, ← integral_Ico_eq_integral_Ioc,
      ← setIntegral_congr_fun measurableSet_Ico he, setIntegral_const,Real.volume_real_Ico_of_le hl,
      smul_eq_mul]
    ring

variable {g : Gas} {J : ℝ → ℝ} {C : ℝ} {φ : Gas} {n : ℕ}

def flowRate (g : Gas) (J : ℝ → ℝ) (φ : Gas) (n : ℕ) (t : ℝ) :=
  rateN n φ (path g J n t)

theorem grid_int (g : Gas) (J : ℝ → ℝ) (φ : Gas) (n i : ℕ) :
    IntervalIntegrable (flowRate g J φ n) volume 0 ((i:ℝ)*mesh g J n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]
    exact ih.trans (grid_cell (mesh_pos g J n) i (fun j => rateN n φ (seq g J n j))).1

theorem rate_int (g : Gas) (J : ℝ → ℝ) (φ : Gas) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (flowRate g J φ n) (Icc 0 t) := by
  let h := mesh g J n
  have hu : t ≤ ((index h t + 1 : ℕ) : ℝ)*h := by
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (stamp_bounds (mesh_pos g J n) ht).2.2.le
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.trans hu)).mp
    (grid_int g J φ n (index h t + 1))
  exact hi.mono_set (Icc_subset_Icc le_rfl hu)

theorem grid_sum (hg : Initial g) (hj : Injection J) (hf : Probe φ C)
    (i : ℕ) (hi : (i:ℝ)*mesh g J n ≤ n) :
    (∫ v, φ v ∂seq g J n i) = (∫ v, φ v * g v) + φ 0 * J ((i:ℝ)*mesh g J n) +
      1/2 * ∫ t in (0:ℝ)..((i:ℝ)*mesh g J n), flowRate g J φ n t := by
  induction i with
  | zero => simp [seq,law_int hg,hj.2.2]
  | succ i ih =>
    rw [Nat.cast_succ] at hi ⊢
    let h := mesh g J n
    have hp : 0 < h := mesh_pos _ _ _
    have h0 : 0 ≤ (i:ℝ)*h := by positivity
    have hl : (i:ℝ)*h ≤ ((i:ℝ)+1)*h := by linarith
    have hs := seq_state hg hj i (hl.trans hi)
    let : IsFiniteMeasure (seq g J n i) := hs.fin
    have hc := grid_cell hp i (fun j => rateN n φ (seq g J n j))
    have he : (∫ t in ((i:ℝ)*h)..(((i:ℝ)+1)*h), flowRate g J φ n t) =
        h * rateN n φ (seq g J n i) := hc.2
    have hint : IntervalIntegrable (flowRate g J φ n) volume ((i:ℝ)*h) (((i:ℝ)+1)*h) :=
      hc.1
    have hj' := hj.2.1 (show (i:ℝ)*h ∈ Ici 0 from h0)
      (show ((i:ℝ)+1)*h ∈ Ici 0 from h0.trans hl) hl
    have hw := step_test (δ := h) (n := n) (permit hg hj h0 (hl.trans hi) hs)
      (sub_nonneg.mpr hj') hf
    unfold h at he hint hw
    rw [seq,show prob g J n = fun z => mesh g J n * trunc n z from rfl,hw,ih (hl.trans hi),
      ← intervalIntegral.integral_add_adjacent_intervals (grid_int g J φ n i) hint,he]
    ring

theorem stamp_sum (hg : Initial g) (hj : Injection J) (hf : Probe φ C)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ n) :
    (∫ v, φ v ∂path g J n t) = (∫ v, φ v * g v) + φ 0 * J (stamp (mesh g J n) t) +
      1/2 * ∫ a in Icc 0 (stamp (mesh g J n) t), flowRate g J φ n a := by
  have hl := stamp_bounds (mesh_pos g J n) ht
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl.1]
  exact grid_sum hg hj hf _ (hl.2.1.trans hu)

end Approx

end Matter
end

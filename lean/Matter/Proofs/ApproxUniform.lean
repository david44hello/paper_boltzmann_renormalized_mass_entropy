-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxSum
public import Matter.Proofs.ApproxTight

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

abbrev P := FiniteMeasure V

def F (g : Gas) (J : ℝ → ℝ) (n : ℕ) (t : ℝ) : P := pack (path g J n t)

variable {g : Gas} {J : ℝ → ℝ} {n : ℕ} {s t T : ℝ} {φ : Gas} {C : ℝ}

theorem good_time (hg : Initial g) (hj : Injection J) (ht : t ∈ Icc 0 T)
    (hn : T ≤ n) : State g J (stamp (mesh g J n) t) (path g J n t) ∧
      (path g J n t).real univ ≤ mass g + J T ∧
      (F g J n t : Measure V) = path g J n t := by
  have h := path_state hg hj ht.1 (ht.2.trans hn)
  let : IsFiniteMeasure (path g J n t) := h.fin
  have hl := stamp_bounds (mesh_pos g J n) ht.1
  refine ⟨h,?_,coe_pack _⟩
  rw [h.mass_eq]
  exact add_le_add le_rfl (hj.2.1 hl.1 (ht.1.trans ht.2) (hl.2.1.trans ht.2))

theorem slice_compact (hg : Initial g) (hj : Injection J) (T : ℝ) :
    ∃ K : Set P, IsCompact K ∧ ∀ n : ℕ, T ≤ n → ∀ t ∈ Icc 0 T, F g J n t ∈ K := by
  obtain ⟨K,hk,hm⟩ := tight e (fun _ => le_rfl) (mass g + J T) (energy g)
  refine ⟨K,hk,fun n hn t ht => ?_⟩
  obtain ⟨h,hM,_⟩ := good_time hg hj ht hn
  let : IsFiniteMeasure (path g J n t) := h.fin
  exact hm _ hM h.ki h.en.le

theorem pair_compact (hg : Initial g) (hj : Injection J) (T : ℝ) :
    ∃ K : Set (FiniteMeasure Phase), IsCompact K ∧ ∀ n : ℕ, T ≤ n →
    ∀ t ∈ Icc 0 T, pack ((F g J n t : Measure V).prod (F g J n t : Measure V)) ∈ K := by
  let M := mass g + J T
  obtain ⟨K,hk,hm⟩ := tight e₂ e₂_bound (M^2) (2*M*energy g)
  refine ⟨K,hk,fun n hn t ht => ?_⟩
  obtain ⟨h,hM,he⟩ := good_time hg hj ht hn
  let : IsFiniteMeasure (path g J n t) := h.fin
  rw [he]
  obtain ⟨h1,h2⟩ := pair_moment h.ki
  refine hm _ ?_ h1 ?_
  · rw [pair_mass]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hM 2
  · rw [h2,h.en]
    have h0 : 0 ≤ energy g := h.en ▸ integral_nonneg e_nn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) h0

theorem rates_bounded (hg : Initial g) (hj : Injection J) (hf : Probe φ C) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, T ≤ n → ∀ t ∈ Icc 0 T, |flowRate g J φ n t| ≤ B := by
  obtain ⟨B,hB,hb⟩ := rate_bound hf
  refine ⟨B*(mass g + J T)^2,by positivity,fun n hn t ht => ?_⟩
  obtain ⟨h,hM,_⟩ := good_time hg hj ht hn
  let : IsFiniteMeasure (path g J n t) := h.fin
  exact (hb _ n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hM 2) hB)

end Approx

end Matter
end

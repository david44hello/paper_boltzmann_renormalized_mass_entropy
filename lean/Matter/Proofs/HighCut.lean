-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem high_cut {g : Gas} (hm : Measurable g) (hi : Integrable g)
    (hp : 0 < mass g) :
    ∃ (κ z : ℝ) (Z : Set V), 0 < κ ∧ 0 < z ∧ MeasurableSet Z ∧
      volume Z = ENNReal.ofReal z ∧ (∀ w ∈ Z, κ ≤ g w) := by
  have hex : ∃ n : ℕ, volume {v | (1:ℝ)/(n+1) ≤ g v} ≠ 0 := by
    by_contra! h
    have ha (n : ℕ) : ∀ᵐ v, ¬ (1:ℝ)/(n+1) ≤ g v := by
      rw [ae_iff]
      simpa using h n
    have hg : ∀ᵐ v, g v ≤ 0 := by
      filter_upwards [ae_all_iff.mpr ha] with v hv
      exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun n => (lt_of_not_ge (hv n)).le)
    exact hp.not_ge (integral_nonpos_of_ae hg)
  obtain ⟨n,hn⟩ := hex
  let k := (1:ℝ)/(n+1)
  have hk : 0 < k := by unfold k; positivity
  have hf := (hi.measure_ge_lt_top hk).ne
  exact ⟨k,(volume {v | k ≤ g v}).toReal,_,hk,ENNReal.toReal_pos hn hf,
    measurableSet_le measurable_const hm,(ENNReal.ofReal_toReal hf).symm,fun _ h => h⟩

theorem upper_cut {g : Gas} (hi : Integrable g) {z : ℝ} (hz : 0 < z) :
    ∃ L : ℝ, 1 ≤ L ∧ volume {v | L ≤ g v} ≤ ENNReal.ofReal z := by
  let S : ℕ → Set V := fun n => {v | (n:ℝ)+1 ≤ g v}
  have hn (n : ℕ) : NullMeasurableSet (S n) volume :=
    hi.aemeasurable.nullMeasurable measurableSet_Ici
  have ha : Antitone S := by
    intro n m h v hv
    change (m:ℝ)+1 ≤ g v at hv
    change (n:ℝ)+1 ≤ g v
    exact le_trans (add_le_add (Nat.cast_le.mpr h) le_rfl) hv
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨n,hn⟩ := exists_nat_gt (g v)
    have hh : (n:ℝ)+1 ≤ g v := mem_iInter.mp hv n
    linarith
  have ht := tendsto_measure_iInter_atTop hn ha
    ⟨0,(hi.measure_ge_lt_top (by norm_num : 0 < ((0:ℕ):ℝ)+1)).ne⟩
  rw [he,measure_empty] at ht
  obtain ⟨n,h⟩ := (ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hz))).exists
  exact ⟨(n:ℝ)+1, by simp,le_of_lt h⟩
end Matter
end

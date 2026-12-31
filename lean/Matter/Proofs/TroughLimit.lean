-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem trough_limit {A : ℝ → ℝ} {a α : ℝ} (ha : OscHyp A a α)
    {f g : ℝ → ℝ} {S T B D : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 T)) (hg : Tendsto g (𝓝[>] 0) (𝓝 S))
    (h : ∀ r ∈ Ioc (0:ℝ) 1, f r ≤ g r + B + D * (A r + r^2)) :
    T ≤ S + B := by
  have htr : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 / ((n : ℝ) + 1) ∧
      A r < 1 / ((n : ℝ) + 1) := by
    intro n
    exact ha.troughs _ (by positivity)
  choose r hr using htr
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n => (hr n).1.le) (fun n => (hr n).2.1.le)
  have hA : Tendsto (fun n => A (r n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n => (ha.positive _ (hr n).1).le) (fun n => (hr n).2.2.le)
  have hrpos : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hr0, Eventually.of_forall (fun n => (hr n).1)⟩
  have hright : Tendsto
      (fun n => g (r n) + B + D * (A (r n) + r n ^ 2))
      atTop (𝓝 (S + B + D * (0 + 0 ^ 2))) :=
    ((hg.comp hrpos).add tendsto_const_nhds).add
      (tendsto_const_nhds.mul (hA.add (hr0.pow 2)))
  have hle : ∀ᶠ n in atTop,
      f (r n) ≤ g (r n) + B + D * (A (r n) + r n ^ 2) := by
    filter_upwards [hr0.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact h (r n) ⟨(hr n).1, le_of_lt hn⟩
  simpa using le_of_tendsto_of_tendsto (hf.comp hrpos) hright hle

end Matter
end

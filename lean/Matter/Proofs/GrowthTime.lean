-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GrowthWeight
public import Matter.Proofs.FlightODE

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

def curve (φ : Gas) (μ : ℝ → Measure V) (g : Gas) (x : ℝ) :=
  1 + (∫ v, φ v * g v) + 1/2 * ∫ a in (0:ℝ)..x, weakRate osc φ (μ a)

theorem curve_eq {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource osc g J μ) {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    curve (weight r) μ g x = 1 + ∫ v, weight r v ∂μ x := by
  have hb := (h.balance _ (weight_test hr) x hx).2
  rw [weight_zero,zero_mul,add_zero] at hb
  rw [curve,intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc,hb]
  ring

theorem curve_reg {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource osc g J μ) {r : ℝ} (hr : 0 < r) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    AbsolutelyContinuousOnInterval (curve (weight r) μ g) s t ∧
    ∀ᵐ x ∂volume.restrict (Icc s t),
      deriv (curve (weight r) μ g) x = 1/2 * weakRate osc (weight r) (μ x) := by
  let f := fun x => weakRate osc (weight r) (μ x)
  have ht := hs.trans hst.le
  have hi : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (h.balance _ (weight_test hr) t ht).1
  have hsub : uIcc s t ⊆ uIcc (0:ℝ) t := by
    rw [uIcc_of_le ht,uIcc_of_le hst.le]
    exact Icc_subset_Icc hs le_rfl
  have ha := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  let c := 1 + ∫ v, weight r v * g v
  constructor
  · exact ac_comp_smooth (ha.mono hsub) (g := fun y => c + 1/2 * y) (by fun_prop)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
  have hmem : x ∈ uIcc (0:ℝ) t := hsub (by rwa [uIcc_of_le hst.le])
  have he := hx hmem 0 (by simp)
  exact ((he.const_mul (1/2:ℝ)).const_add c).deriv

end Growth

end Matter
end

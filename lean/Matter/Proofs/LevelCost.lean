-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.CostPair
public import Matter.Proofs.CostSqrt
public import Matter.Proofs.RateMeas

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

open Classical in
def truncatedCost (g : Gas) (J : ℤ) : ℝ≥0∞ :=
  ∫⁻ v, if below (J+1) g v then ENNReal.ofReal |Q hard g v| else 0

private theorem integrate_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f d w : X → ℝ≥0∞} {a b : ℝ}
    (hd : AEMeasurable d μ)
    (h : ∀ᵐ u ∂μ, f u ≤ ENNReal.ofReal a * d u + ENNReal.ofReal b * w u) :
    (∫⁻ u, f u ∂μ) ≤ ENNReal.ofReal a * (∫⁻ u, d u ∂μ) + ENNReal.ofReal b * ∫⁻ u, w u ∂μ := by
  have hm : AEMeasurable (fun u => ENNReal.ofReal a * d u) μ := aemeasurable_const.mul hd
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem slice_cost (g : Gas) {ε : ℝ} (he : 0 < ε) (J : ℤ)
    (hp : ∀ᵐ v, 0 ≤ g v)
    (hf : ∀ b, ∀ᵐ v, collision hard g b v ≠ ⊤)
    (hm : let d := fun (v w : V) (σ : Direction) => ENNReal.ofReal (hard v w σ) *
        diss (g v * g w) (g (left v w σ) * g (right v w σ))
      AEMeasurable (fun v => ∫⁻ w, ∫⁻ σ, d v w σ ∂angular) volume ∧
      ∀ᵐ v, AEMeasurable (fun w => ∫⁻ σ, d v w σ ∂angular) volume ∧
        ∀ᵐ w, AEMeasurable (d v w) angular) :
    truncatedCost g J ≤ ENNReal.ofReal ((2+2/ε)*4) * dissipation hard g +
      ENNReal.ofReal ε * upperCount g J := by
  classical
  rw [dissipation, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, mul_assoc,
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  unfold truncatedCost upperCount
  refine integrate_cost hm.1 ?_
  filter_upwards [hm.2, post_nonnegative g hp, hf true, hf false] with v hme hpos hgf hlf
  split_ifs with h
  · refine RatePair.sub_le ?_ hlf hgf he
    refine integrate_rate_pair hme.1 ?_
    filter_upwards [hme.2,hpos] with w hw hpw
    refine integrate_rate_pair hw ?_
    filter_upwards [hpw] with σ hσ
    exact rate_pair_point hσ.1 hσ.2 he (by simp [hard,grad])
  exact zero_le

theorem low_velocity_cost {F : Trajectory} {T ε : ℝ}
    (sol : Solution circle hard (Icc 0 T) F) (he : 0 < ε) (J : ℤ) :
    levels F T truncatedCost J ≤ ENNReal.ofReal ((2+2/ε)*4) * totalD circle hard F 0 T +
      ENNReal.ofReal ε * levels F T upperCount J := by
  have hm := diss_measurable one_cutoff sol
  have hf (b : Bool) : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ᵐ x ∂space circle, ∀ᵐ v, collision hard (slice (F t) x) b v ≠ ⊤ := by
    have h : ∀ᵐ z ∂timePhase circle 0 T, eventRate hard F b z ≠ ⊤ :=
      (sol.rates b).1.filter_mono (ae_mono (timePhase_le le_rfl le_rfl))
    have : SFinite (space circle) := by
      change SFinite ((volume : Measure V).restrict cube)
      infer_instance
    have : SFinite (phase circle) := by unfold phase; infer_instance
    filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
    exact Measure.ae_ae_of_ae_prod ht
  unfold levels totalD
  refine integrate_cost hm.1 ?_
  filter_upwards [hm.2, ae_restrict_mem (μ := volume) measurableSet_Icc, ae_all_iff.mpr hf]
    with t hmt ht hft
  refine integrate_cost hmt.1 ?_
  have hpt : ∀ᵐ x ∂space circle, ∀ᵐ v, 0 ≤ F t (x,v) := by
    apply ae_restrict_of_ae
    exact Measure.ae_ae_of_ae_prod (sol.nonneg t ht)
  filter_upwards [hmt.2, hpt, ae_all_iff.mpr hft] with x hx hp hf'
  exact slice_cost _ he J hp hf' hx

theorem low_cost_bound {F : Trajectory} {T : ℝ}
    (sol : Solution circle hard (Icc 0 T) F) (hd : totalD circle hard F 0 T ≠ ⊤) (J : ℤ)
    (hw : levels F T upperCount J ≠ ⊤) :
    levels F T truncatedCost J ≤ ENNReal.ofReal (8 * (totalD circle hard F 0 T).toReal +
      9 * Real.sqrt ((levels F T upperCount J).toReal * (totalD circle hard F 0 T).toReal)) := by
  have hf : levels F T truncatedCost J ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (low_velocity_cost sol zero_lt_one J)
  rw [← ENNReal.ofReal_toReal hf]
  refine ENNReal.ofReal_le_ofReal (choose_cost_scale ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_)
  intro ε he
  have h := ENNReal.toReal_mono (by finiteness) (low_velocity_cost sol he J)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal he.le, mul_assoc] at h
  exact h

end Matter
end

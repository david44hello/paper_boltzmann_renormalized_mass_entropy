-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverPath
public import Matter.Proofs.RecoverLoss

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem path_pos {v : V} (h : Solution κ g J μ f) (ht : 0 < T)
    (ha : AbsolutelyContinuousOnInterval (path κ f v) 0 T)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 T), f t v = path κ f v t) :
    ∀ t ∈ Icc 0 T, 0 ≤ path κ f v t := by
  have hc := ha.continuousOn
  rw [uIcc_of_le ht.le] at hc
  have eq : (fun t => max 0 (path κ f v t)) =ᵐ[volume.restrict (Icc 0 T)] path κ f v := by
    filter_upwards [he] with t hv
    exact max_eq_right (hv ▸ h.nn t v)
  exact fun t ht' => (max_eq_right_iff.mp (Measure.eqOn_Icc_of_ae_eq volume ht.ne eq
    (by fun_prop) hc ht'))

theorem log_ac {u : ℝ → ℝ} (ht : 0 < T) (ha : AbsolutelyContinuousOnInterval u 0 T)
    (hu : ∀ t ∈ Icc 0 T, 0 ≤ u t) :
    AbsolutelyContinuousOnInterval (fun t => Real.log (1 + u t)) 0 T := by
  have hc := ac_comp_smooth ha (g := fun x => 1+x) (by fun_prop)
  obtain ⟨M,hM⟩ := hc.exists_bound
  have hlog : ContDiffOn ℝ 1 Real.log (Icc 1 M) := by
    refine Real.contDiffOn_log.mono fun x hx => ?_
    exact (zero_lt_one.trans_le hx.1).ne'
  obtain ⟨K,hK⟩ := hlog.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  apply hK.comp_absolutelyContinuousOnInterval _ hc
  intro t hmem
  have hb := hM t hmem
  rw [uIcc_of_le ht.le] at hmem
  exact ⟨le_add_of_nonneg_right (hu t hmem),(le_abs_self _).trans hb⟩

theorem Solution.scaled_nn (h : Solution κ g J μ f) (b p) : 0 ≤ scaled κ f b p :=
  div_nonneg ENNReal.toReal_nonneg (add_nonneg zero_le_one (h.nn _ _))

theorem Solution.scaled_meas (h : Solution κ g J μ f) (b) : Measurable (scaled κ f b) :=
  (h.rm b).ennreal_toReal.div (measurable_const.add h.joint)

theorem Solution.scaled_time (h : Solution κ g J μ f) (b T) :
    ∀ᵐ v, IntegrableOn (fun s => scaled κ f b (s,v)) (Icc 0 T) := by
  filter_upwards [h.time_integrable b T] with v hv
  apply hv.mono' ((h.scaled_meas b).comp (measurable_id.prodMk
    (measurable_const (a := v)))).aestronglyMeasurable
  apply ae_of_all
  intro t
  change ‖scaled κ f b (t,v)‖ ≤ current κ f b v t
  rw [Real.norm_eq_abs,abs_of_nonneg (h.scaled_nn _ _)]
  exact div_le_self ENNReal.toReal_nonneg (le_add_of_nonneg_right (h.nn _ _))

theorem Solution.gain_bound (h : Solution κ g J μ f) (ht : 0 < T) :
    ∀ᵐ v, (∫ t in Icc 0 T, scaled κ f true (t,v)) ≤
      f T v + ∫ t in Icc 0 T, scaled κ f false (t,v) := by
  filter_upwards [h.path_ac ht.le,h.rep T,h.duhamel ht.le,
    h.scaled_time true T,h.scaled_time false T] with v hac he hT hi hj
  have hn := path_pos h ht hac.1 he
  have hl := log_ac ht hac.1 hn
  have hd : (fun t => scaled κ f true (t,v) - scaled κ f false (t,v)) =ᵐ[volume.restrict (Icc 0 T)]
      deriv (fun t => Real.log (1 + path κ f v t)) := by
    filter_upwards [he,hac.2] with t he' hd'
    have hp : 0 < 1 + path κ f v t := he' ▸ (add_pos_of_pos_of_nonneg zero_lt_one (h.nn t v))
    have hx := ((hd'.const_add (1:ℝ)).log hp.ne').deriv
    rw [hx]
    change current κ f true v t / (1 + f t v) - current κ f false v t / (1 + f t v) = _
    rw [← sub_div,he']
    rfl
  have ha := hl.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.le,← integral_Icc_eq_integral_Ioc,
    ← integral_congr_ae hd,integral_sub hi hj] at ha
  have hl0 := Real.log_nonneg (le_add_of_nonneg_right (hn 0 ⟨le_rfl,ht.le⟩))
  have hlT := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (hn T ⟨ht.le,le_rfl⟩))
  rw [hT]
  linarith

end Recover

end Matter
end

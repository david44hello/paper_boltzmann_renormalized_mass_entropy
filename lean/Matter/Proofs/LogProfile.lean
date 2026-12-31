-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LocalProfile
public import Matter.Proofs.VelocityTrace

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {F : Trajectory} {T : ℝ} {h : Field}

def transportLog (h : Field) (p : ℝ × V) := Real.log (1 + h p)
def transportSource (h : Field) (p : ℝ × V) :=
  (gainV (toProfile h) (toProfile h) p.2 p.1 -
    frequency (toProfile h) p.1 p.2 * h p) / (1 + h p)

lemma Represents.source_meas (rep : Represents F h) : Measurable (transportSource h) := by
  have hg : Measurable (fun p : ℝ × V => gainV (toProfile h) (toProfile h) p.2 p.1) :=
    Measurable.ennreal_toReal (tagged_meas rep.borel rep.borel)
  exact (hg.sub (rep.borel.freq.mul rep.measurable)).div (measurable_const.add rep.measurable)

lemma Represents.source_eq (rep : Represents F h) (sol : Solution circle hard (Icc 0 T) F)
    {β : ℝ → ℝ} (hb : Allowed β) (hd : ∀ s, 0 ≤ s → deriv β s = (1+s)⁻¹) :
    (fun z : SpaceTime => deriv β (F z.1 z.2) * qRate hard F z) =ᵐ[volume.restrict (Icc 0 T ×ˢ univ)]
      fun z => liftField (transportSource h) z.2 := by
  let G := fun z : SpaceTime => deriv β (F z.1 z.2) * qRate hard F z
  have hm : AEMeasurable G (volume.restrict (Icc 0 T ×ˢ univ)) :=
    ((hb.1.continuous_deriv le_rfl).measurable.comp_aemeasurable sol.measurable.aemeasurable).mul
      (q_measurable_whole sol)
  let μ := volume.restrict (Icc 0 T)
  have he : (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) =
      μ.prod (volume : Measure Phase) := (whole_volume T).symm
  rw [he] at hm ⊢
  have hl := lift_meas _ rep.source_meas
  refine eq_by_sections hm (hl.comp measurable_snd).aemeasurable ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with t ht
  have hm' : AEMeasurable (fun p : Phase => G (t,p)) :=
    (hm.measurable_mk.comp (show Measurable (fun p : Phase => (t,p)) by fun_prop)).aemeasurable.congr
      (EventuallyEq.symm ht)
  refine eq_by_sections (μ := (volume : Measure V)) (ν := (volume : Measure V))
    hm' hl.aemeasurable ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (rep.equal t)] with x hx
  have hx' : ∀ᵐ v, slice (F t) x v = h (x 0,v) := hx
  filter_upwards [hx',rep.gain _ hx',rep.loss _ hx'] with v hv hg hl'
  change deriv β (slice (F t) x v) * Q hard (slice (F t) x) v = transportSource h (x 0,v)
  rw [hv,hd _ (rep.nn _),Q,hg,hl',ENNReal.toReal_mul]
  change _ * (_ - _ * (ENNReal.ofReal (h (x 0,v))).toReal) = _
  rw [ENNReal.toReal_ofReal (rep.nn _)]
  unfold transportSource gainV frequency
  rw [div_eq_mul_inv,mul_comm]

lemma Represents.gain_finite (rep : Represents F h) (sol : Solution circle hard univ F) :
    ∀ᵐ v : V, ∀ᵐ x : ℝ, tagged (toProfile h x) (toProfile h x) v ≠ ⊤ := by
  have hr := (sol.rates true).1
  rw [univ_prod_univ, Measure.restrict_univ] at hr
  obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod hr).exists
  have hm := tagged_meas rep.borel rep.borel
  apply (Measure.ae_ae_comm (p := fun x v =>
    tagged (toProfile h x) (toProfile h x) v ≠ ⊤)
    (measurableSet_eq_fun hm measurable_const).compl).mp
  apply from_axis
  filter_upwards [Measure.ae_ae_of_ae_prod ht, Measure.ae_ae_of_ae_prod (rep.equal t)] with x hx hg
  filter_upwards [hx, rep.gain (x 0) (g := slice (F t) x) hg] with v hv he
  exact he.symm.trans_ne hv

lemma Represents.linear_eq (rep : Represents F h) (sol : Solution circle hard (Icc 0 T) F)
    (st : Steady F) (ht : 0 ≤ T) (lin : LinearTraces) :
    ∀ᵐ p : Phase, ∃ l : ℝ → ℝ, AbsolutelyContinuousOnInterval l 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), l t = transportLog h (p.1 0+t*p.2 0,p.2) ∧
        HasDerivAt l (transportSource h (p.1 0+t*p.2 0,p.2)) t := by
  obtain ⟨β,hb,he,hd⟩ := log_extension
  let H := fun z : SpaceTime => liftField (transportLog h) z.2
  let R := fun z : SpaceTime => liftField (transportSource h) z.2
  let D := Icc 0 T ×ˢ (univ : Set Phase)
  have hhe : (fun z : SpaceTime => β (F z.1 z.2)) =ᵐ[volume.restrict D] H := by
    have hm := hb.1.continuous.comp_aestronglyMeasurable sol.measurable
    have hl := lift_meas (transportLog h) ((measurable_const.add rep.measurable).log)
    rw [← whole_volume] at hm ⊢
    letI : SFinite (phase .whole) := by change SFinite (volume : Measure Phase); infer_instance
    refine eq_by_sections hm.aemeasurable (hl.comp measurable_snd).aemeasurable ?_
    filter_upwards with t
    filter_upwards [rep.equal t] with p hp
    change β (F t p) = _
    rw [hp]
    exact he _ (rep.nn _)
  have hre := rep.source_eq sol hb hd
  have hH : LocallyIntegrableOn H D volume := by
    refine LocallyIntegrableOn.congr hhe ?_
    have hcl : IsLocallyClosed D := (isClosed_Icc.prod isClosed_univ).isLocallyClosed
    rw [locallyIntegrableOn_iff hcl]
    intro K hK hk
    have hm := hb.1.continuous.comp_aestronglyMeasurable sol.measurable
    refine ((local_steady sol ht st).integrableOn_compact_subset hK hk).mono'
      (hm.mono_measure (Measure.restrict_mono hK le_rfl)) ?_
    filter_upwards [(density_nonneg_ae sol).filter_mono
      (ae_mono (Measure.restrict_mono hK le_rfl))] with z hz
    change ‖β (F z.1 z.2)‖ ≤ F z.1 z.2
    change 0 ≤ F z.1 z.2 at hz
    rw [Real.norm_eq_abs, he _ hz,abs_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + F z.1 z.2)]
  have hR : LocallyIntegrableOn R D volume := by
    refine LocallyIntegrableOn.congr hre ?_
    refine LocallyIntegrableOn.congr ?_ ((sol.rates true).2.sub (sol.rates false).2)
    filter_upwards [density_nonneg_ae sol] with z hz
    change 0 ≤ F z.1 z.2 at hz
    simp only [Pi.sub_apply, Function.uncurry, hd _ hz, qRate,Q, ← sub_div, div_eq_mul_inv]
    ring
  have hh := lin T H R ht hH hR (by
    intro φ hφ
    refine Eq.trans ?_ (sol.equation β hb φ hφ)
    apply integral_congr_ae
    filter_upwards [hhe,hre] with z h1 h2
    exact congrArg₂ (· + ·) (congrArg (· * along φ z) h1.symm) (congrArg (· * φ z) h2.symm))
  simpa only [H,R,liftField,trav,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hh

end Slab

end Matter
end

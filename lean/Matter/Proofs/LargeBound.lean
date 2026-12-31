-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.BadPost
public import Matter.Proofs.ThresholdComparison
public import Matter.Proofs.DensityTransfer
public import Matter.Proofs.BorelObs
public import Matter.Rates

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem dissIntegrand_borel {g : Gas} (hm : Measurable g) (v : V) :
    Measurable (dissIntegrand g v) := by
  have h₁ : Measurable (fun p : PartnerSpace => g v * g p.1) :=
    measurable_const.mul (hm.comp measurable_fst)
  have h₂ : Measurable (fun p : PartnerSpace => g (left v p.1 p.2) * g (right v p.1 p.2)) :=
    (hm.comp (show Measurable (fun p : PartnerSpace => left v p.1 p.2) by
      unfold left; fun_prop)).mul (hm.comp (show Measurable
        (fun p : PartnerSpace => right v p.1 p.2) by unfold right; fun_prop))
  have h₃ : Measurable (fun p : PartnerSpace => hard v p.1 p.2) := by
    simp only [hard,grad,Real.rpow_one,mul_one]
    fun_prop
  exact h₃.ennreal_ofReal.mul (measurable_diss_pair.comp (h₁.prodMk h₂))

private theorem cost_on_sparse {g : Gas} {R κ L c : ℝ} {Z : Set V} {v : V}
    (hp : ∀ v, 0 ≤ g v) (hκ : 0 < κ) (hc : 0 < c) (hZ : ∀ w ∈ Z, κ ≤ g w)
    (hv : R ≤ g v)
    (ht : ∀ r ≥ R, ∀ x ≥ κ*r, ∀ y : ℝ, 0 ≤ y → y ≤ L^2 →
      ENNReal.ofReal ((κ/8)*r*Real.log r) ≤ diss x y)
    (p : PartnerSpace) (h : p ∈ sparse Z {u | L ≤ g u} c v) :
    ENNReal.ofReal (c * (κ/8)) * ENNReal.ofReal (logDensity g v) ≤ dissIntegrand g v p := by
  have hx : κ*g v ≤ g v*g p.1 :=
    (mul_le_mul_of_nonneg_right (hZ _ h.1.1) (hp v)).trans_eq (mul_comm _ _)
  have h₁ : g (child 1 v p.1 p.2) < L :=
    lt_of_not_ge fun hh => h.2 (Or.inl ⟨h.1.2.2,hh⟩)
  have h₂ : g (child (-1) v p.1 p.2) < L :=
    lt_of_not_ge fun hh => h.2 (Or.inr ⟨h.1.2.2,hh⟩)
  have hl : g (left v p.1 p.2) < L := by simpa [child,left] using h₁
  have hr : g (right v p.1 p.2) < L := by
    simpa [child,right,sub_eq_add_neg] using h₂
  have hprod := mul_le_mul hl.le hr.le (hp _) ((hp _).trans hl.le)
  rw [← sq] at hprod
  have hd := ht _ hv _ hx _ (mul_nonneg (hp _) (hp _)) hprod
  have hspeed : c ≤ hard v p.1 p.2 := by
    simpa [hard,grad] using h.1.2.1
  have heq : ENNReal.ofReal (c * (κ/8)) * ENNReal.ofReal (logDensity g v) =
      ENNReal.ofReal c * ENNReal.ofReal ((κ/8)*g v*Real.log (g v)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hc.le]
    unfold logDensity
    congr 1
    ring
  rw [heq]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hspeed) hd

private theorem density_measurable {g : Gas} (hm : Measurable g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable g) (hmass : 0 < mass g) :
    ∃ R c : ℝ, 1 ≤ R ∧ 0 < c ∧
      ENNReal.ofReal c * (∫⁻ v in {v | R ≤ g v}, ENNReal.ofReal (logDensity g v))
        ≤ dissipation hard g := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  obtain ⟨κ,z,Z,hκ,hz,hZ,hZ',hk⟩ := high_cut hm hi hmass
  obtain ⟨c,hc,hsep⟩ := separated_set hz hZ'
  obtain ⟨L,hL,hsmall⟩ := upper_cut hi (show 0 < z/8192 by positivity)
  obtain ⟨R,hR,ht⟩ := high_threshold hκ hL
  let A := (c * (κ/8)) * (z/8)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨R,A/4,hR,by positivity,?_⟩
  let D (v : V) := ∫⁻ p, dissIntegrand g v p ∂partnerMeasure
  have hb (v : V) (hv : R ≤ g v) :
      ENNReal.ofReal A * ENNReal.ofReal (logDensity g v) ≤ D v := by
    have hs := sparse_size hz hZ (measurableSet_le measurable_const hm) hsmall hc v (hsep v)
    let K := ENNReal.ofReal (c * (κ/8)) * ENNReal.ofReal (logDensity g v)
    calc
      _ = K * ENNReal.ofReal (z/8) := by
        unfold K A
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
      _ ≤ K * partnerMeasure (sparse Z {u | L ≤ g u} c v) :=
        mul_le_mul_of_nonneg_left hs bot_le
      _ = ∫⁻ _p in sparse Z {u | L ≤ g u} c v, K ∂partnerMeasure := (setLIntegral_const _ _).symm
      _ ≤ D v := by
        have hme : MeasurableSet (sparse Z {u | L ≤ g u} c v) := by
          have hmid : MeasurableSet {p : PartnerSpace | mid v p.1 p.2} := by
            unfold mid project
            exact measurableSet_le (by fun_prop) measurable_const
          have hb (e : ℝ) : MeasurableSet (badPost e {u | L ≤ g u} v) :=
            hmid.inter (measurableSet_le measurable_const
              (hm.comp (show Measurable (fun p : PartnerSpace => child e v p.1 p.2)
                by unfold child; fun_prop)))
          exact ((hZ.preimage measurable_fst).inter
            ((measurableSet_le measurable_const (show Measurable
              (fun p : PartnerSpace => ‖v-p.1‖) by fun_prop)).inter hmid)).diff
                ((hb 1).union (hb (-1)))
        refine le_trans ?_ (setLIntegral_le_lintegral (sparse Z {u | L ≤ g u} c v) _)
        exact setLIntegral_mono' hme (cost_on_sparse hp hκ hc hk hv ht)
  have hd : dissipation hard g = (∫⁻ v, D v)/4 := by
    unfold dissipation
    congr 1
    apply lintegral_congr
    intro v
    exact (lintegral_prod _ (dissIntegrand_borel hm v).aemeasurable).symm
  rw [hd, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,mul_assoc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine le_trans ?_ (setLIntegral_le_lintegral {v | R ≤ g v} _)
  exact setLIntegral_mono' (measurableSet_le measurable_const hm) hb

theorem high_density : LargeDensityEstimate := by
  intro g hp hi hg
  let hm := hi.aemeasurable
  let f := fun v => max 0 (hm.mk g v)
  have hf : Measurable f := measurable_const.max hm.measurable_mk
  have he : g =ᵐ[volume] f := by
    filter_upwards [hp,hm.ae_eq_mk] with v hv hv'
    simp [f,← hv',hv]
  have hm' : mass g = mass f := integral_congr_ae he
  obtain ⟨R,c,hR,hc,hd⟩ := density_measurable hf (fun _ => le_max_left _ _)
    (hi.congr he) (hg.trans_eq hm')
  refine ⟨R,c,hR,hc,?_⟩
  obtain ⟨h₁,h₂⟩ := density_transfer he R
  rw [h₁,h₂]
  exact hd

end Matter
end

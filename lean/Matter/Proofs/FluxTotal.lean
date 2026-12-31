-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Outflow

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b : ℝ} {f u : Profile}

lemma abs_speed (v : V) : ENNReal.ofReal |v 0| ≤ speed v := by
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0

lemma flux_finite (hf : Borel f) (ha : endpoint f a) (hb : endpoint f b)
    (g : V → ℝ) (hg : ∀ v, g v = a ∨ g v = b) :
    (∫⁻ v, ENNReal.ofReal |v 0| * f (g v) v) ≠ ⊤ := by
  have hm : Measurable (fun v => speed v * f a v) := speed_meas.mul (hf.at_x a)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha.2,hb.2⟩) ?_
  unfold moment
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun v => ?_
  refine (mul_le_mul_of_nonneg_right (abs_speed v) zero_le).trans ?_
  rcases hg v with he|he
  · rw [he]; exact le_add_of_nonneg_right zero_le
  · rw [he]; exact le_add_of_nonneg_left zero_le

lemma exit_finite (hf : Borel f) (ha : endpoint f a) (hb : endpoint f b) :
    exitFlux a b f ≠ ⊤ :=
  flux_finite hf ha hb (endAt a b) (fun v => by unfold endAt; split <;> simp)

lemma entry_finite (hf : Borel f) (ha : endpoint f a) (hb : endpoint f b) :
    entryFlux a b f ≠ ⊤ :=
  flux_finite hf ha hb (startAt a b) (fun v => by unfold startAt; split <;> simp)

lemma outflow_balance (hf : Borel f) (hu : Borel u) (hout : ∀ᵐ v, Outflow a b f u v)
    (hfin : lossSum a b f u ≠ ⊤) : exitFlux a b u = entryFlux a b f := by
  have hl : Measurable (fun p : ℝ × V => rate (f p.1) p.2 * u p.1 p.2) :=
    Measurable.mul (rate_meas hf) hu
  have hg : Measurable (fun p : ℝ × V => tagged (f p.1) (u p.1) p.2) := tagged_meas hf hu
  have ho : Measurable (fun v => ENNReal.ofReal |v 0| * u (endAt a b v) v) :=
    (show Measurable (fun v : V => ENNReal.ofReal |v 0|) by fun_prop).mul (hu.at_end a b)
  have hi : Measurable (fun v => ENNReal.ofReal |v 0| * f (startAt a b v) v) :=
    (show Measurable (fun v : V => ENNReal.ofReal |v 0|) by fun_prop).mul (hf.at_start a b)
  have he : lossSum a b f u = (∫⁻ x in Icc a b, ∫⁻ v, tagged (f x) (u x) v) := by
    apply lintegral_congr_ae
    filter_upwards with x
    exact (tagged_total _ _ (hf.at_x x) (hu.at_x x)).symm
  apply (ENNReal.cancel_of_ne hfin).injective_right
  dsimp only
  rw [add_comm, add_comm _ (entryFlux a b f)]
  calc
    _ = entryFlux a b f + (∫⁻ x in Icc a b, ∫⁻ v, tagged (f x) (u x) v) := by
      unfold exitFlux entryFlux lossSum
      rw [lintegral_lintegral_swap hl.aemeasurable, lintegral_lintegral_swap (f := fun x v => tagged (f x) (u x) v) hg.aemeasurable,
        ← lintegral_add_left ho, ← lintegral_add_left hi]
      exact lintegral_congr_ae (hout.mono fun v hv => hv.balance)
    _ = _ := by rw [← he]

structure Balanced (a b : ℝ) (f : Profile) : Prop where
  flux : entryFlux a b f ≤ exitFlux a b f
  exact_count : exitFlux a b f ≤ entryFlux a b f → lossSum a b f f ≠ ⊤

theorem Thin.balanced (h : Thin a b f) (ha : endpoint f a) (hb : endpoint f b)
    (tr : ∀ᵐ v, Trace a b f v) : Balanced a b f := by
  let u := incoming a b f
  have hm : Borel u := incoming_meas _ _ h.meas
  have hout : ∀ᵐ v, Outflow a b f u v := incoming_outflow h.toMedium tr
  have hfin : lossSum a b f u ≠ ⊤ := h.incoming_finite ha hb
  have he := outflow_balance h.meas hm hout hfin
  have hle : (fun v => ENNReal.ofReal |v 0| * u (endAt a b v) v) ≤ᵐ[volume]
      fun v => ENNReal.ofReal |v 0| * f (endAt a b v) v :=
    hout.mono fun v hv => mul_le_mul_of_nonneg_left hv.bound zero_le
  refine ⟨he.symm.le.trans (lintegral_mono_ae hle),?_⟩
  intro hflux
  have hmv : Measurable (fun v => ENNReal.ofReal |v 0| * f (endAt a b v) v) :=
    (show Measurable (fun v : V => ENNReal.ofReal |v 0|) by fun_prop).mul (h.meas.at_end a b)
  have hv := ae_eq_of_ae_le_of_lintegral_le hle
    (show exitFlux a b u ≠ ⊤ from he ▸ entry_finite h.meas ha hb)
    hmv.aemeasurable (hflux.trans he.symm.le)
  have heq : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ v, f x v = u x v := by
    apply (Measure.ae_ae_comm (p := fun x v => f x v = u x v)
      (measurableSet_eq_fun h.meas hm)).mpr
    filter_upwards [hout,hv] with v h1 h2
    exact h1.equality h2
  have hs : lossSum a b f f = lossSum a b f u := by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    apply lintegral_congr_ae
    filter_upwards [hx] with v hxx
    rw [hxx]
  exact hs ▸ hfin

end Slab

end Matter
end

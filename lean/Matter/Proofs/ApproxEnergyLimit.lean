-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxBalance
public import Matter.Proofs.ApproxEnergyCut
public import Matter.Proofs.EnergyPositive

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

theorem cap_int (n : ℕ) (μ : Measure V) [IsFiniteMeasure μ] : Integrable (cap n) μ := by
  obtain ⟨_,h⟩ := cap_probes
  obtain ⟨_,hb⟩ := (h n).bounded
  exact int_bdd (h n).cont.measurable hb

theorem cap_tends {μ : Measure V} (hi : Integrable e μ) :
    Tendsto (fun n => ∫ v, cap n v ∂μ) atTop (𝓝 (∫ v, e v ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence e
    (fun n => (cap_test n).2.1.continuous.aestronglyMeasurable) hi
      (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (cap_nn n v)]; exact cap_le n v
  · exact tendsto_const_nhds.congr' ((cap_event v).mono fun _ he => he.symm)

variable {g : Gas} {J : ℝ → ℝ} {ν : ℝ → P} {t : ℝ}

theorem limit_cap_bound (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (ht : 0 ≤ t) (i : ℕ) : (∫ v, cap i v ∂(ν t : Measure V)) ≤ energy g := by
  obtain ⟨_,hp⟩ := cap_probes
  have h := (obs_cont (hp i)).continuousAt.tendsto.comp (hν t ht)
  apply le_of_tendsto h
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)).filter_mono
    U_le] with n hn
  obtain ⟨hs,_,hF⟩ := good_time hg hj (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) hn
  let : IsFiniteMeasure (path g J n t) := hs.fin
  change (∫ v, cap i v ∂(F g J n t : Measure V)) ≤ _
  rw [hF,← hs.en]
  exact integral_mono (cap_int _ _) hs.ki (cap_le i)

theorem finite_energy (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (ht : 0 ≤ t) :
    Integrable e (ν t : Measure V) ∧ (∫ v, e v ∂(ν t : Measure V)) ≤ energy g := by
  let μ : Measure V := ν t
  have he : (∫⁻ v, ENNReal.ofReal (e v) ∂μ) ≤ ENNReal.ofReal (energy g) := by
    let f := fun (n : ℕ) v => ENNReal.ofReal (cap n v)
    have hm (n) : Measurable (f n) := (cap_test n).2.1.continuous.measurable.ennreal_ofReal
    have lim (v) : liminf (fun n => f n v) atTop = ENNReal.ofReal (e v) := by
      have h : Tendsto (fun n => f n v) atTop (𝓝 (ENNReal.ofReal (e v))) :=
        tendsto_const_nhds.congr' ((cap_event v).mono fun i hi => congrArg ENNReal.ofReal hi.symm)
      exact h.liminf_eq
    simp_rw [← lim]
    apply (lintegral_liminf_le hm).trans
    refine le_trans (b := liminf (fun _ : ℕ => ENNReal.ofReal (energy g)) atTop) ?_ (by simp)
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (cap_int n μ) (ae_of_all _ (cap_nn n))]
    exact ENNReal.ofReal_le_ofReal (limit_cap_bound hg hj hν ht n)
  have hi : Integrable e μ := ⟨e_cont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ e_nn)).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi,le_of_tendsto (cap_tends hi) (Eventually.of_forall (limit_cap_bound hg hj hν ht))⟩

end Approx

end Matter
end

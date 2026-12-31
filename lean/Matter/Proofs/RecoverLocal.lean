-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverLog

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem Solution.rate_finite (h : Solution κ g J μ f) (b) :
    ∀ᵐ p ∂volume.restrict (Ici 0 ×ˢ (univ : Set V)), rate κ f b p.1 p.2 ≠ ⊤ := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict, Measure.restrict_univ]
  have hm : MeasurableSet {p : ℝ × V | rate κ f b p.1 p.2 ≠ ⊤} :=
    (measurableSet_eq_fun (h.rm b) measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm
    (p := fun s v => rate κ f b s v ≠ ⊤) hm]
  have he : Ici (0:ℝ) = ⋃ n : ℕ, Icc (0:ℝ) n := by
    ext t
    simp only [mem_Ici,mem_iUnion,mem_Icc]
    exact ⟨fun ht => (exists_nat_ge t).imp (fun n hn => ⟨ht,hn⟩),fun ⟨n,hn,_⟩ => hn⟩
  have hf : ∀ᵐ v, ∀ n : ℕ, sumRate κ f b n v ≠ ⊤ := ae_all_iff.mpr fun n => h.time_fin b n
  filter_upwards [hf] with v hv
  rw [he,ae_restrict_iUnion_iff]
  exact fun n => (ae_lt_top (h.rm_time b v) (hv n)).mono (fun _ hx => hx.ne)

theorem Solution.loss_time (h : Solution κ g J μ f) (T) :
    ∀ᵐ v, (∫ t in Icc 0 T, scaled κ f false (t,v)) ≤
      volume.real (Icc 0 T) * guardRate κ (mass g + J T) v := by
  filter_upwards [h.scaled_time false T,(volume : Measure V).ae_ne 0] with v hi hv
  have hh : IntegrableOn (fun _ => guardRate κ (mass g + J T) v) (Icc 0 T) :=
    continuousOn_const.integrableOn_Icc
  rw [← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae hi hh ((ae_restrict_mem measurableSet_Icc).mono
    fun t ht => h.loss_bound ht hv)

theorem Solution.both_time (h : Solution κ g J μ f) (ht : 0 < T) (b : Bool) :
    ∀ᵐ v, (∫ t in Icc 0 T, ‖scaled κ f b (t,v)‖) ≤
      f T v + volume.real (Icc 0 T) * guardRate κ (mass g + J T) v := by
  filter_upwards [h.gain_bound ht,h.loss_time T] with v hg hl
  simp only [Real.norm_eq_abs,abs_of_nonneg (h.scaled_nn _ _)]
  cases b
  · exact hl.trans (le_add_of_nonneg_left (h.nn _ _))
  · exact hg.trans (add_le_add_right hl _)

theorem Solution.box_rate (h : Solution κ g J μ f) (ht : 0 < T) (b : Bool)
    {K : Set V} (hk : IsCompact K) :
    IntegrableOn (scaled κ f b) (Icc 0 T ×ˢ K) := by
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  apply (integrable_prod_iff' (h.scaled_meas b).aestronglyMeasurable).mpr
  refine ⟨ae_restrict_of_ae (h.scaled_time b T),?_⟩
  have hg := locallyIntegrable_iff.mp (guard_integrable κ (mass g + J T)) K hk
  have hm := (h.integrable ht.le).integrableOn (s := K)
  have hi := hm.add (hg.const_mul (volume.real (Icc 0 T)))
  refine hi.mono' ((h.scaled_meas b).stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (h.both_time ht b)] with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hv

theorem Solution.rates (h : Solution κ g J μ f) (b : Bool) :
    LocalRate volume (Ici 0 ×ˢ univ)
      (fun p : ℝ × V => collision κ.B (f p.1) b p.2) (Function.uncurry f) := by
  refine ⟨h.rate_finite b,?_⟩
  apply (locallyIntegrableOn_iff (isClosed_Ici.prod isClosed_univ).isLocallyClosed).mpr
  intro S hs hk
  obtain ⟨T,hT,hb⟩ := (hk.image continuous_fst).isBounded.exists_pos_norm_lt
  refine (h.box_rate hT b (hk.image continuous_snd)).mono_set ?_
  intro p hp
  exact ⟨⟨(hs hp).1,(le_abs_self _).trans (hb p.1 (mem_image_of_mem _ hp)).le⟩,
    mem_image_of_mem _ hp⟩

end Recover

end Matter
end

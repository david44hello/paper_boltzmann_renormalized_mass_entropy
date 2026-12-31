-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RateFubini
public import Matter.Proofs.RateSlice
public import Matter.Proofs.RateMeas
public import Matter.Proofs.RateTest
public import Matter.Proofs.LawPos
public import Matter.Proofs.CutSlice
public import Matter.Proofs.MeetRate
public import Matter.Proofs.PairMomSize

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem rate_law {Ω : Region} {s t T : ℝ} {B : Kernel} {F : Trajectory} {ν : Measure Quad}
    (sol : Solution Ω B (Icc 0 T) F) (hs : 0 ≤ s) (ht : t ≤ T) (hν : PairLaw Ω B F s t ν) :
    RateLaw Ω B F s t ν := by
  intro gain β hβ hβ'
  have hq : Measurable (fun p : Quad => ENNReal.ofReal (productAt gain p) * β p.1.1) := by
    apply Measurable.mul
    · cases gain <;> simp only [productAt, Bool.false_eq_true, ↓reduceIte, incoming, outgoing] <;>
        fun_prop
    · exact hβ.comp (measurable_fst.comp measurable_fst)
  obtain ⟨hf, hR⟩ := rate_measurable sol hs ht
  have hmeas := (hR gain).mul (hβ.comp_aemeasurable hf)
  rw [hν _ hq, phase_lintegral Ω s t
    (fun z => eventRate B F gain z * β (F z.1 z.2)) hmeas]
  apply lintegral_congr_ae
  filter_upwards [slice_nonnegative sol hs ht] with u hu
  apply lintegral_congr_ae
  filter_upwards [hu] with x hx
  exact observe_rate _ B gain β hβ' hx

theorem real_integrable_of_count {ν : Measure Quad} {f : Quad → ℝ}
    (hm : Measurable f) (hp : ∀ᵐ p ∂ν, 0 ≤ f p)
    (hi : (∫⁻ p, ENNReal.ofReal (f p) ∂ν) ≠ ⊤) : Integrable f ν := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_top_iff_ne_top.mpr ?_
  have h : (fun p => ENNReal.ofReal ‖f p‖) =ᵐ[ν] fun p => ENNReal.ofReal (f p) := by
    filter_upwards [hp] with p h
    rw [Real.norm_eq_abs, abs_of_nonneg h]
  rwa [lintegral_congr_ae h]

theorem incoming_integrable {Ω : Region} {s t T : ℝ} {B : Kernel} {F : Trajectory}
    {ν : Measure Quad} (sol : Solution Ω B (Icc 0 T) F) (hs : 0 ≤ s) (ht : t ≤ T)
    (hn : number Ω B F 0 T ≠ ⊤) (hν : PairLaw Ω B F s t ν) :
    Integrable incoming ν := by
  have hp := pair_law_positive hν (slice_nonnegative sol hs ht)
  have heq := rate_law sol hs ht hν false (fun _ => 1) measurable_const
    (fun _ => ENNReal.one_ne_top)
  simp only [mul_one, productAt, Bool.false_eq_true, ↓reduceIte] at heq
  refine real_integrable_of_count (by unfold incoming; fun_prop) ?_ ?_
  · exact hp.mono fun p h => mul_nonneg h.1 h.2.1
  · rw [heq]
    exact count_on_interval hs ht hn ((rate_measurable sol hs ht).2 false)

theorem pair_cutD {Ω : Region} {s t T : ℝ} {B : Kernel} {F : Trajectory}
    {ν : Measure Quad} (sol : Solution Ω B (Icc 0 T) F) (hs : 0 ≤ s) (ht : t ≤ T)
    (hν : PairLaw Ω B F s t ν) (hsy : PairSymmetry ν) (hi : Integrable incoming ν)
    (n : ℕ) : (∫ p, momCut n p ∂ν) = cutD Ω B F s t n := by
  obtain ⟨hF, hR⟩ := rate_measurable sol hs ht
  have hp := pair_law_positive hν (slice_nonnegative sol hs ht)
  have hb : Measurable (cutLog n) := by
    unfold cutLog clip
    fun_prop
  apply rate_to_cut
  intro gain
  refine rate_test_real (rate_law sol hs ht hν) gain ?_ ?_ hF (hR gain)
    _ hb _ (cut_log_bound n)
  · cases gain
    · exact hi
    · exact pair_symmetric_size hsy hi
  · filter_upwards [hp] with p h
    cases gain
    · exact mul_nonneg h.1 h.2.1
    · exact mul_nonneg h.2.2.1 h.2.2.2

end Matter
end

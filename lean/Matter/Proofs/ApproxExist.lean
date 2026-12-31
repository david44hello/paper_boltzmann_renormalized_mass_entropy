-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxConservation

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {g : Gas} {J : ℝ → ℝ} {ν : ℝ → P}

private theorem cap_tail {μ : Measure V} [IsFiniteMeasure μ] (hi : Integrable e μ)
    (n : ℕ) {R : ℝ} (hR : rad n ≤ R) :
    (∫⁻ v in {v : V | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2) ∂μ) ≤
      ENNReal.ofReal ((∫ v, e v ∂μ) - ∫ v, cap n v ∂μ) := by
  have hnn : 0 ≤ᵐ[μ] (fun v => e v - cap n v) :=
    ae_of_all _ fun v => sub_nonneg.mpr (cap_le _ _)
  have hs : MeasurableSet {v : V | R ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
  have hi' : Integrable (fun v => e v - cap n v) μ := hi.sub (cap_int n μ)
  rw [← integral_sub hi (cap_int n μ),ofReal_integral_eq_lintegral_ofReal hi' hnn,
    ← lintegral_indicator hs]
  apply lintegral_mono
  intro v
  by_cases hv : R ≤ ‖v‖
  · simp only [indicator_of_mem (show v ∈ {v : V | R ≤ ‖v‖} from hv),
      cap_outer _ _ (hR.trans hv), sub_zero,e,le_refl]
  · exact (indicator_of_notMem (show v ∉ {v : V | R ≤ ‖v‖} from hv) _).trans_le bot_le

theorem uniform_tail (hg : Initial g) (hj : Injection J) (hν : Limits g J ν)
    (T : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 T,
    (∫⁻ v in {v : V | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2) ∂(ν t : Measure V)) <
      ENNReal.ofReal ε := by
  let G := fun n t => ∫ v, cap n v ∂(ν t : Measure V)
  have hc (n : ℕ) : ContinuousOn (G n) (Icc 0 T) := by
    obtain ⟨C,hp⟩ := from_radial (cap_test n)
    exact (weak_cont hg hj hν _ hp.cont hp.bounded).mono Icc_subset_Ici_self
  have hm (t : ℝ) (_ : t ∈ Icc 0 T) : Monotone (fun n => G n t) :=
    fun i j hij => integral_mono (cap_int _ _) (cap_int _ _) (cap_mono hij)
  have ht (t : ℝ) (h : t ∈ Icc 0 T) :
      Tendsto (fun n => G n t) atTop (𝓝 (energy g)) := by
    rw [← conserved hg hj hν h.1]
    exact cap_tends (finite_energy hg hj hν h.1).1
  have hu := Monotone.tendstoUniformlyOn_of_forall_tendsto (f := fun _ => energy g)
    isCompact_Icc hc hm continuousOn_const ht
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε he).exists
  filter_upwards [eventually_ge_atTop (rad n)] with R hR
  intro t h
  refine (cap_tail (finite_energy hg hj hν h.1).1 n hR).trans_lt ?_
  rw [conserved hg hj hν h.1, ENNReal.ofReal_lt_ofReal_iff he]
  have hr := hn t h
  rw [Real.dist_eq] at hr
  exact (le_abs_self _).trans_lt hr

/-- The explicit kernel in Theorem 1.2 admits a global weak solution with
the prescribed source. Energy follows from bounded smooth tests after
compactness. No higher moment of the initial state is needed. -/
theorem exists_source (hg : Initial g) (hj : Injection J) :
    ∃ μ, WeakSource osc g J μ := by
  obtain ⟨ν,hν⟩ := choose_limits hg hj
  exact ⟨fun t => ν t,initial_limit hg hj hν,fun _ _ => measure_ne_top _ _,
    fun _ ht => iso_limit hg hj hν ht,weak_cont hg hj hν,
    fun _ ht => conserved_extended hg hj hν ht,
    fun T _ => uniform_tail hg hj hν T,balance hg hj hν⟩

end Approx

end Matter
end

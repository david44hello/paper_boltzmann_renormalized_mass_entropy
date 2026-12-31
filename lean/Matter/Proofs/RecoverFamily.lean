-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverWeighted
public import Matter.Proofs.RecoverNoPoint
public import Matter.Proofs.Moments
public import Matter.Proofs.EnergyPositive

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

def frozen (μ : ℝ → Measure V) (t : ℝ) := μ (max t 0)

theorem frozen_meas {μ : ℝ → Measure V}
    (hfin : ∀ t ≥ 0, μ t univ ≠ ⊤)
    (hc : ∀ φ : V → ℝ, Continuous φ → (∃ C : ℝ, ∀ v, |φ v| ≤ C) →
      ContinuousOn (fun t => ∫ v, φ v ∂μ t) (Ici 0)) : Measurable (frozen μ) := by
  letI hf : ∀ t, IsFiniteMeasure (frozen μ t) := fun t => ⟨lt_top_iff_ne_top.mpr (hfin _ (le_max_right t 0))⟩
  let ν : ℝ → FiniteMeasure V := fun t => (⟨frozen μ t,hf t⟩ : FiniteMeasure V)
  have hc : Continuous ν := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h1 := hc f f.continuous ⟨‖f‖,fun v => f.norm_coe_le_norm v⟩
    exact (h1.comp_continuous (f := fun y : ℝ => max y 0) (by fun_prop)
      (fun y => le_max_right y 0)).tendsto t
  have hm (S : Set V) (hs : IsClosed S) : Measurable (fun t => frozen μ t S) := by
    apply UpperSemicontinuous.measurable
    rw [upperSemicontinuous_iff_limsup_le]
    exact fun t => FiniteMeasure.limsup_measure_closed_le_of_tendsto (hc.tendsto t) hs
  exact Measurable.measure_of_isPiSystem (by rw [BorelSpace.measurable_eq (α := V),
    borel_eq_generateFrom_isClosed]) isPiSystem_isClosed hm (hm _ isClosed_univ)

/-- Only measurability of the family is needed at time zero. This
also covers an instantaneous addition to the mass at the initial time. -/
structure Data (κ : Model) (g : Gas) (J : ℝ → ℝ) (μ : ℝ → Measure V) : Prop where
  initial : μ 0 = law g
  finite : ∀ t ≥ 0, μ t univ ≠ ⊤
  radial : ∀ t ≥ 0, Isotropic (μ t)
  energy_eq : ∀ t ≥ 0,
    (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂μ t) = ENNReal.ofReal (energy g)
  balance : SourceBalance κ.A g J μ
  mass_eq : ∀ t ≥ 0, (μ t).real univ = mass g + J t

theorem zero_injection : Injection (fun _ => 0) :=
  ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl,rfl⟩

structure Family (κ : Model) (g : Gas) (J : ℝ → ℝ) (μ : ℝ → Measure V) : Prop where
  init : Initial g
  mono : MonotoneOn J (Ici 0)
  start_J : J 0 = 0
  weak : Data κ g J μ
  meas : Measurable (frozen μ)
  zero : ∀ t ≥ 0, atom μ t = 0

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}

theorem family_of_weak (hi : Initial g) (hj : Injection J)
    (hw : WeakSource κ.A g J μ) (ha : ∀ t ≥ 0, atom μ t = 0) :
    Family κ g J μ :=
  ⟨hi,hj.2.1,hj.2.2,
    ⟨hw.initial,hw.finite,hw.radial,hw.energy_eq,hw.balance,fun _ ht => weak_mass hw ht⟩,
    frozen_meas hw.finite hw.continuous,ha⟩

theorem Family.mass_bound (h : Family κ g J μ) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    (μ t).real univ ≤ mass g + J T := by
  rw [h.weak.mass_eq t ht.1]
  exact add_le_add le_rfl (h.mono ht.1 (ht.1.trans ht.2) ht.2)

theorem frozen_eq {t : ℝ} (ht : 0 ≤ t) : frozen μ t = μ t := by
  rw [frozen,max_eq_left ht]

theorem Family.fin (h : Family κ g J μ) {t : ℝ} (ht : 0 ≤ t) : IsFiniteMeasure (μ t) :=
  ⟨lt_top_iff_ne_top.mpr (h.weak.finite _ ht)⟩

theorem Family.np (h : Family κ g J μ) {t : ℝ} (ht : 0 ≤ t) : NullSingletonClass (μ t) := by
  let : IsFiniteMeasure (μ t) := h.fin ht
  apply no_points (h.weak.radial _ ht)
  exact (ENNReal.toReal_eq_zero_iff _).mp (h.zero _ ht) |>.resolve_right (measure_ne_top _ _)

theorem Family.en (h : Family κ g J μ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable e (μ t) ∧ (∫ v, e v ∂μ t) = energy g := by
  have hi : Integrable e (μ t) := by
    refine ⟨e_cont.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ e_nn)).mpr ?_⟩
    change (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂μ t) < ⊤
    rw [h.weak.energy_eq _ ht]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ e_nn) hi.aestronglyMeasurable]
  unfold e
  rw [h.weak.energy_eq _ ht,ENNReal.toReal_ofReal (positive_energy h.init).le]

def batches (μ : ℝ → Measure V) (t : ℝ) := trials (frozen μ t)

theorem Family.meas_trials (h : Family κ g J μ) : Measurable (batches μ) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let ν : ℝ → FiniteMeasure V := fun t => (⟨frozen μ t,h.fin (le_max_right t 0)⟩ : FiniteMeasure V)
  have hm : Measurable ν := h.meas.subtype_mk
  let ξ := fun t => ((ν t : Measure V).prod (ν t : Measure V))
  have hξ : Measurable ξ := FiniteMeasure.measurable_fun_prod.comp (hm.prodMk hm)
  let η : ℝ → FiniteMeasure Phase := fun t => (⟨ξ t,by unfold ξ; infer_instance⟩ : FiniteMeasure Phase)
  have hη : Measurable η := hξ.subtype_mk
  exact FiniteMeasure.measurable_fun_prod.comp
    (hη.prodMk (measurable_const (a := (⟨angular,by infer_instance⟩ : FiniteMeasure Direction))))

end Recover

end Matter
end

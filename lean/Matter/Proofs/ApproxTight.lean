-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxConserve
public import Matter.Proofs.ApproxProbe

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

open scoped NNReal

def pack {X : Type*} [MeasurableSpace X] (μ : Measure X) : FiniteMeasure X :=
  open Classical in if h : IsFiniteMeasure μ then ⟨μ,h⟩ else 0

@[simp] theorem coe_pack {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    (pack μ : Measure X) = μ := by simp [pack,show IsFiniteMeasure μ by infer_instance]

/-- Compact envelope for all time slices with fixed bounds on mass
and the integral of a coercive weight. -/
theorem tight {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → ℝ) (hf : ∀ x, ‖x‖^2 ≤ f x) (M E : ℝ) :
    ∃ K : Set (FiniteMeasure X), IsCompact K ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ], μ.real univ ≤ M → Integrable f μ →
        (∫ x, f x ∂μ) ≤ E → pack μ ∈ K := by
  let R := fun n : ℕ => (n:ℝ) + 1
  let L := fun n => Metric.closedBall (0 : X) (R n)
  let u : ℕ → ℝ≥0 := fun n => (E * scale n).toNNReal
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,Function.comp_def,mul_zero,Real.toNNReal_zero] using
      (continuous_real_toNNReal.tendsto _).comp (scale_zero.const_mul E)
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (u := u) (K := L) M.toNNReal hu (fun n => isCompact_closedBall _ _) (Or.inl inferInstance),
    fun μ _ hm hi he => ?_⟩
  have hb (S : Set X) : ((pack μ S) : ℝ) = μ.real S := by
    rw [FiniteMeasure.coeFn_def,coe_pack]
    rfl
  constructor
  · rw [FiniteMeasure.mass, ← NNReal.coe_le_coe, hb]
    exact hm.trans (Real.le_coe_toNNReal _)
  intro n
  have h1 : 1 ≤ R n := le_add_of_nonneg_left (by positivity)
  have hp := zero_lt_one.trans_le h1
  have hsub : (L n)ᶜ ⊆ {x : X | R n ≤ f x} := by
    intro x hx
    have hx' : R n < ‖x‖ := by simpa [L,Metric.mem_closedBall] using hx
    exact (show R n ≤ ‖x‖^2 by nlinarith).trans (hf x)
  have hnn := ae_of_all μ (fun x => (sq_nonneg _).trans (hf x))
  have hb' := (mul_meas_ge_le_integral_of_nonneg hnn hi (R n)).trans he
  rw [← NNReal.coe_le_coe,hb]
  apply le_trans _ (Real.le_coe_toNNReal _)
  apply (measureReal_mono hsub).trans
  rw [show E * scale n = E / R n by unfold R scale; ring, le_div_iff₀ hp,mul_comm]
  exact hb'

def e₂ (p : Phase) := e p.1 + e p.2

theorem e₂_bound (p : Phase) : ‖p‖^2 ≤ e₂ p := by
  rw [Prod.norm_def,e₂,e,e,max_def]
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem pair_moment {μ : Measure V} [IsFiniteMeasure μ] (hi : Integrable e μ) :
    Integrable e₂ (μ.prod μ) ∧
      (∫ p, e₂ p ∂μ.prod μ) = 2 * μ.real univ * (∫ v, e v ∂μ) := by
  refine ⟨(hi.comp_fst μ).add (hi.comp_snd μ),?_⟩
  unfold e₂
  rw [integral_add (hi.comp_fst μ) (hi.comp_snd μ),integral_fun_fst,integral_fun_snd,smul_eq_mul]
  ring

theorem pair_mass (μ : Measure V) [IsFiniteMeasure μ] :
    (μ.prod μ).real univ = (μ.real univ)^2 := by
  rw [← univ_prod_univ,measureReal_prod_prod,pow_two]

end Approx

end Matter
end

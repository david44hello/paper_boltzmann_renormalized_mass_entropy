-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverLocal
public import Matter.Proofs.RecoverChain
public import Matter.Proofs.RenormIntegrable

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

variable {β : ℝ → ℝ} {φ : ℝ × V → ℝ}

theorem Solution.box_density (h : Solution κ g J μ f) (T : ℝ) :
    IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set V)) := by
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  apply (integrable_prod_iff h.joint.aestronglyMeasurable).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact h.integrable ht.1
  have hc : MonotoneOn (fun t => mass g + J t) (Icc 0 T) :=
    fun _ hs _ ht hst => add_le_add le_rfl (h.mono hs.1 ht.1 hst)
  refine (hc.integrableOn_isCompact (μ := volume) isCompact_Icc).integrable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (h.nn _ _)]
  exact (h.mass_eq ht.1).symm

theorem Solution.box_beta (h : Solution κ g J μ f) (hb : Allowed β)
    {K : Set V} (hk : IsCompact K) (T : ℝ) :
    IntegrableOn (fun p => β (f p.1 p.2)) (Icc 0 T ×ˢ K) := by
  obtain ⟨C,_,_,hh⟩ := allowed_bounds hb
  have hi : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ K) :=
    (h.box_density T).mono_set (fun p hp => ⟨hp.1,mem_univ _⟩)
  have hc : IntegrableOn (fun _ => |β 0|) (Icc 0 T ×ˢ K) :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod hk)
  apply ((hi.const_mul C).add hc).mono' (hb.1.continuous.measurable.comp h.joint).aestronglyMeasurable
  apply ae_of_all
  intro p
  have hm := hh _ _ (h.nn p.1 p.2) le_rfl
  rw [sub_zero,abs_of_nonneg (h.nn _ _)] at hm
  change ‖β (f p.1 p.2)‖ ≤ C * f p.1 p.2 + |β 0|
  rw [Real.norm_eq_abs]
  rw [abs_le] at hm ⊢
  constructor <;> linarith [le_abs_self (β 0),neg_le_abs (β 0)]

theorem Solution.box_deriv (h : Solution κ g J μ f) (hb : Allowed β)
    {K : Set V} (hk : IsCompact K) (ht : 0 < T) :
    IntegrableOn (fun p => deriv β (f p.1 p.2) * rhs κ f p.2 p.1) (Icc 0 T ×ˢ K) := by
  obtain ⟨C,hC⟩ := hb.2
  have hd := (hb.1.continuous_deriv le_rfl).measurable.comp h.joint
  have hi := (h.box_rate ht true hk).sub (h.box_rate ht false hk)
  apply (hi.abs.const_mul C).mono' (hd.mul h.rhs_meas).aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖deriv β (f p.1 p.2) * rhs κ f p.2 p.1‖ ≤ C * |scaled κ f true p - scaled κ f false p|
  have h0 := h.nn p.1 p.2
  have hp : 0 < 1 + f p.1 p.2 := by positivity
  unfold scaled
  rw [Real.norm_eq_abs,abs_mul,← sub_div,abs_div,abs_of_pos hp,← mul_div_assoc,le_div_iff₀ hp]
  change |deriv β (f p.1 p.2)| * |rhs κ f p.2 p.1| * (1 + f p.1 p.2) ≤ C * |rhs κ f p.2 p.1|
  rw [mul_comm _ (1 + _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC _ h0) (abs_nonneg _)

theorem Solution.test_int (h : Solution κ g J μ f) (hb : Allowed β) (hφ : HomTest (Ici 0) φ)
    {K : Set V} (hk : IsCompact K) (ht : 0 < T) :
    IntegrableOn (testEq κ f β φ) (Icc 0 T ×ˢ K) := by
  have hc : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod hk
  exact ((h.box_beta hb hk T).mul_continuousOn (dt_cont hφ).continuousOn hc).add
    ((h.box_deriv hb hk ht).mul_continuousOn hφ.1.continuous.continuousOn hc)

end Recover

end Matter
end

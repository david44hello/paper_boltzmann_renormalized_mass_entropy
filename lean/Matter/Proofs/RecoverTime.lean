-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverBundle
public import Matter.Proofs.FlightODE

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

def current (κ : Model) (f : Flow) (b : Bool) (v : V) (s : ℝ) := (rate κ f b s v).toReal
def rhs (κ : Model) (f : Flow) (v : V) (s : ℝ) := Q κ.B (f s) v
def path (κ : Model) (f : Flow) (v : V) (t : ℝ) := f 0 v + ∫ s in (0:ℝ)..t, rhs κ f v s

theorem Solution.fm_time (h : Solution κ g J μ f) (v : V) : Measurable (fun t => f t v) :=
  h.joint.of_uncurry_right

theorem Solution.rm_time (h : Solution κ g J μ f) (b) (v : V) :
    Measurable (fun t => rate κ f b t v) :=
  (h.rm b).of_uncurry_right

theorem Solution.time_fin (h : Solution κ g J μ f) (b T) :
    ∀ᵐ v, sumRate κ f b T v ≠ ⊤ := by
  have := h.proj_finite b T
  have hfin : (∫⁻ v, (sumRate κ f b T * E) v) ≠ ⊤ := by
    have he := measure_ne_top (proj (sumRate κ f b T)) univ
    rwa [proj,weighted,Measure.map_apply e_cont.measurable MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  filter_upwards [ae_lt_top ((h.sum_meas b T).mul E_meas) hfin,
    (volume : Measure V).ae_ne 0] with v hv hn
  have he : E v ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne'
  intro ht
  rw [Pi.mul_apply,ht,ENNReal.top_mul he] at hv
  exact lt_irrefl _ hv

theorem Solution.time_integrable (h : Solution κ g J μ f) (b T) :
    ∀ᵐ v, IntegrableOn (current κ f b v) (Icc 0 T) := by
  filter_upwards [h.time_fin b T] with v hv
  exact integrable_toReal_of_lintegral_ne_top (h.rm_time b v).aemeasurable hv

theorem Solution.time_rhs (h : Solution κ g J μ f) (ht : 0 ≤ T) :
    ∀ᵐ v, IntervalIntegrable (rhs κ f v) volume 0 T := by
  filter_upwards [h.time_integrable true T,h.time_integrable false T] with v ha hb
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (ha.sub hb)

theorem Solution.duhamel (h : Solution κ g J μ f) (ht : 0 ≤ t) :
    ∀ᵐ v, f t v = path κ f v t := by
  filter_upwards [h.time_fin false t,h.time_fin true t,h.balance ht] with v hm hp he
  have hi (b) (hb : sumRate κ f b t v ≠ ⊤) :
      IntegrableOn (current κ f b v) (Icc 0 t) ∧
      (∫ s in Icc 0 t, current κ f b v s) = (sumRate κ f b t v).toReal :=
    ⟨integrable_toReal_of_lintegral_ne_top (h.rm_time b v).aemeasurable hb,
     integral_toReal (h.rm_time b v).aemeasurable (ae_lt_top (h.rm_time b v) hb)⟩
  have ee := congrArg ENNReal.toReal he
  simp only [side,Pi.add_apply,F,ENNReal.toReal_add ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal (h.nn _ _)] at ee
  unfold path
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
  change f t v = f 0 v + ∫ s in Icc 0 t, current κ f true v s - current κ f false v s
  rw [integral_sub (hi true hp).1 (hi false hm).1,(hi true hp).2,(hi false hm).2]
  linarith

end Recover

end Matter
end

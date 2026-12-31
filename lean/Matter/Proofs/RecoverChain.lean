-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverPath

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

def dt (φ : ℝ × V → ℝ) (p : ℝ × V) := deriv (fun s => φ (s,p.2)) p.1
def testEq (κ : Model) (f : Flow) (β : ℝ → ℝ) (φ : ℝ × V → ℝ) (p : ℝ × V) :=
  β (f p.1 p.2) * dt φ p + deriv β (f p.1 p.2) * rhs κ f p.2 p.1 * φ p

theorem test_c1 (hφ : HomTest (Ici 0) φ) : ContDiff ℝ 1 φ :=
  hφ.1.of_le (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))

theorem dt_cont (hφ : HomTest (Ici 0) φ) : Continuous (dt φ) := by
  have hc := test_c1 hφ
  have eq : dt φ = fun p => fderiv ℝ φ p (1,(0:V)) := by
    funext p
    have hh : HasDerivAt (fun s => (s,p.2)) (1,(0:V)) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
    exact ((hc.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hh).deriv
  rw [eq]
  exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem dt_zero {p : ℝ × V} (hp : p ∉ tsupport φ) : dt φ p = 0 := by
  have hm := (show Continuous (fun s : ℝ => (s,p.2)) from
    continuous_id.prodMk continuous_const).tendsto p.1
  have he : (fun s => φ (s,p.2)) =ᶠ[𝓝 p.1] (fun _ => (0:ℝ)) := by
    filter_upwards [hm.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hp)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  exact ((hasDerivAt_const p.1 (0:ℝ)).congr_of_eventuallyEq he).deriv

theorem Solution.chain (h : Solution κ g J μ f) (ht : 0 < T)
    (hb : Allowed β) (hφ : HomTest (Ici 0) φ)
    (hz : ∀ v, φ (T,v) = 0) :
    ∀ᵐ v, (∫ t in Icc 0 T, testEq κ f β φ (t,v)) = 0 := by
  filter_upwards [h.path_ac ht.le,h.rep T] with v hac he
  have ht0 : φ (0,v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    have hi : 0 ∈ interior (Ici (0:ℝ)) := (hφ.2.2 hp).1
    simp at hi
  have hc : ContDiff ℝ 1 (fun s => φ (s,v)) :=
    (test_c1 hφ).comp (show ContDiff ℝ 1 (fun s : ℝ => (s,v)) by fun_prop)
  have hd : AbsolutelyContinuousOnInterval (fun s => φ (s,v)) 0 T := hc.contDiffOn.absolutelyContinuousOnInterval
  have hprod := (ac_comp_smooth hac.1 hb.1).fun_mul hd
  have hi := hprod.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.le,← integral_Icc_eq_integral_Ioc] at hi
  refine Eq.trans (integral_congr_ae ?_) (hi.trans (by simp [hz,ht0]))
  filter_upwards [he,hac.2] with t hv hdv
  have hd₁ := ((hb.1.differentiable one_ne_zero _).hasDerivAt.comp t hdv)
  have hd₂ := (hc.differentiable one_ne_zero t).hasDerivAt
  have hx := (hd₁.mul hd₂).deriv
  simp only [Function.comp_def] at hx ⊢
  dsimp only [testEq,dt]
  rw [hv,add_comm]
  exact hx.symm

end Recover

end Matter
end

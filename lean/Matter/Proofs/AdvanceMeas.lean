-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.SlabRegular
public import Matter.Proofs.ChildApply

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {f u : Profile} {ν : ℝ → V → ℝ}

lemma Borel.at_x (hf : Borel f) (x : ℝ) : Measurable (f x) :=
  hf.comp (show Measurable (fun v : V => (x,v)) by fun_prop)

lemma Borel.at_v (hf : Borel f) (v : V) : Measurable (fun x => f x v) :=
  hf.comp (show Measurable (fun x : ℝ => (x,v)) by fun_prop)

lemma start_meas (a b : ℝ) : Measurable (startAt a b) := by
  unfold startAt
  exact Measurable.ite (measurableSet_lt measurable_const
    (show Measurable (fun v : V => v 0) by fun_prop)) measurable_const measurable_const

lemma end_meas (a b : ℝ) : Measurable (endAt a b) := by
  unfold endAt
  exact Measurable.ite (measurableSet_lt measurable_const
    (show Measurable (fun v : V => v 0) by fun_prop)) measurable_const measurable_const

lemma Borel.at_start (hf : Borel f) (a b : ℝ) :
    Measurable (fun v => f (startAt a b v) v) :=
  hf.comp ((start_meas a b).prodMk measurable_id)

lemma Borel.at_end (hf : Borel f) (a b : ℝ) :
    Measurable (fun v => f (endAt a b v) v) :=
  hf.comp ((end_meas a b).prodMk measurable_id)

lemma inject_meas (a b : ℝ) (hν : Measurable (Function.uncurry ν))
    (hf : Borel f) : Borel (inject a b ν f) := by
  have hs : Measurable (fun p : ℝ × V => startAt a b p.2) := (start_meas a b).comp measurable_snd
  have hd : Measurable (fun p : ℝ × V => depth ν p.1 (startAt a b p.2) p.2) :=
    (depth_meas hν).comp ((measurable_fst.prodMk hs).prodMk measurable_snd)
  exact ((hf.at_start a b).comp measurable_snd).mul
    ((hd.div (show Measurable (fun p : ℝ × V => |p.2 0|) by fun_prop)).neg.exp.ennreal_ofReal)

lemma duration_meas (hν : Measurable (Function.uncurry ν)) :
    Measurable (fun p : (ℝ × ℝ) × V =>
      ENNReal.ofReal (flightTime (depth ν p.1.1 p.1.2) p.2)) := by
  have hv : Measurable (fun p : (ℝ × ℝ) × V => |p.2 0|) := by fun_prop
  exact ((((depth_meas hν).div hv).neg.exp).div hv).ennreal_ofReal

lemma varying_interval {X : Type*} [MeasurableSpace X] {l r : X → ℝ}
    (hl : Measurable l) (hr : Measurable r) {G : X × ℝ → ℝ≥0∞}
    (hG : Measurable G) : Measurable (fun p => ∫⁻ y in uIcc (l p) (r p), G (p,y)) := by
  classical
  let S := {p : X × ℝ | p.2 ∈ uIcc (l p.1) (r p.1)}
  have hs : MeasurableSet S :=
    (measurableSet_le ((hl.min hr).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((hl.max hr).comp measurable_fst))
  have h := (hG.indicator hs).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert h using 1
  funext p
  rw [← lintegral_indicator measurableSet_uIcc]
  exact lintegral_congr_ae (Eventually.of_forall fun y => by simp [S, Set.indicator])

def arrivalTime (ν : ℝ → V → ℝ) (p : (ℝ × ℝ) × V) :=
  ENNReal.ofReal (flightTime (depth ν p.1.1 p.1.2) p.2)

def target (p : (ℝ × V) × ℝ) := ((p.1.1,p.2),p.1.2)

def source (p : (ℝ × V) × ℝ) := (p.2,p.1.2)

lemma duration_at_target (hν : Measurable (Function.uncurry ν)) :
    Measurable (arrivalTime ν ∘ target) := by
  have hd : Measurable (arrivalTime ν) := duration_meas hν
  exact hd.comp (show Measurable target by unfold target; fun_prop)

lemma carry_meas (a b : ℝ) (hν : Measurable (Function.uncurry ν))
    (hf : Borel f) : Borel (carry a b ν f) := by
  have ht : Measurable (fun p : ℝ × V => startAt a b p.2) := (start_meas a b).comp measurable_snd
  have h₁ : Measurable (Function.uncurry f ∘ source) :=
    hf.comp (show Measurable source by unfold source; fun_prop)
  let G := (Function.uncurry f ∘ source) * (arrivalTime ν ∘ target)
  have hg : Measurable G := h₁.mul (duration_at_target hν)
  have h := varying_interval ht (r := Prod.fst) measurable_fst hg
  simp only [G, Pi.mul_apply, Function.comp_apply, arrivalTime, source, target,
    Function.uncurry] at h
  exact h

lemma advance_meas (a b : ℝ) (hν : Measurable (Function.uncurry ν))
    (hf : Borel f) (hu : Borel u) : Borel (advance a b ν f u) :=
  Measurable.add (inject_meas a b hν hf) (carry_meas a b hν (tagged_meas hf hu))

end Slab

end Matter
end

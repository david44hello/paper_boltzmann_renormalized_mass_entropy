-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def obs (B : Kernel) (F : Trajectory) (t : ℝ) (x v w : V) (σ : Direction) : ℝ≥0∞ :=
  ENNReal.ofReal (B v w σ) * diss (F t (x,v) * F t (x,w))
    (F t (x,left v w σ) * F t (x,right v w σ))

theorem measurable_diss_pair :
    Measurable (fun p : ℝ × ℝ => diss p.1 p.2) := by
  have heq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hx : MeasurableSet {p : ℝ × ℝ | p.1 = 0} :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  have hy : MeasurableSet {p : ℝ × ℝ | p.2 = 0} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  unfold diss
  refine Measurable.ite heq measurable_const ?_
  refine Measurable.ite ?_ measurable_const ?_
  · exact hx.union hy
  · exact ((measurable_snd.sub measurable_fst).mul
      (Real.measurable_log.comp (measurable_snd.div measurable_fst))).ennreal_ofReal

theorem borel_obs (γ : ℝ) (b : ℝ → ℝ) (G : Trajectory)
    (hb : Measurable b) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun z : ℝ × V × V × V × Direction =>
      obs (grad γ b) G z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let Z := ℝ × V × V × V × Direction
  have hval (u : Z → V) (hu : Continuous u) :
      Measurable (fun z : Z => G z.1 (z.2.1, u z)) := by
    have harg : Continuous (fun z : Z => (z.1, z.2.1, u z)) := by
      fun_prop
    exact hG.comp harg.measurable
  have hv := hval (fun z => z.2.2.1) (by fun_prop)
  have hw := hval (fun z => z.2.2.2.1) (by fun_prop)
  have hl := hval
    (fun z => left z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by
      unfold left
      fun_prop)
  have hr := hval
    (fun z => right z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by
      unfold right
      fun_prop)
  have hn : Continuous (fun z : Z => ‖z.2.2.1 - z.2.2.2.1‖) := by
    fun_prop
  have hi : Continuous (fun z : Z =>
      inner ℝ (z.2.2.1 - z.2.2.2.1) z.2.2.2.2.val) := by
    fun_prop
  have hγ : Measurable (fun _ : Z => γ) := measurable_const
  have hB : Measurable (fun z : Z =>
      grad γ b z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
    unfold grad
    exact (hn.measurable.pow hγ).mul
      (hb.comp (hi.measurable.div hn.measurable))
  unfold obs
  exact hB.ennreal_ofReal.mul
    (measurable_diss_pair.comp ((hv.mul hw).prodMk (hl.mul hr)))

end Matter
end

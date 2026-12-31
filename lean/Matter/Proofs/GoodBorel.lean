-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Good
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem good_weight_measurable (γ ε : ℝ) {b : ℝ → ℝ} {g : Gas}
    (hb : Measurable b) (hg : Measurable g) (v : V) :
    Measurable (fun z : V × Direction => goodWeight γ ε b g v z.1 z.2) ∧
    Measurable (fun z : V × Direction => changedWeight γ ε b g v z.1 z.2) := by
  have hproject (f : V × Direction → V) (hf : Continuous f) :
      Measurable (fun z => project (f z) z.2) := by
    have hi : Continuous (fun z : V × Direction => inner ℝ (f z) z.2.val) := by
      fun_prop
    exact hi.measurable.div hf.norm.measurable
  have hpow (f : V × Direction → V) (hf : Continuous f) :
      Measurable (fun z => ‖f z‖ ^ γ) := by
    exact hf.norm.measurable.pow measurable_const
  have hsub : Continuous (fun z : V × Direction => v - z.1) :=
    continuous_const.sub continuous_fst
  have hsub' : Continuous (fun z : V × Direction => z.1 - v) :=
    continuous_fst.sub continuous_const
  have hgv : Measurable (fun _ : V × Direction => g v) := measurable_const
  constructor
  · have hc : Continuous (fun z : V × Direction => child ε v z.1 z.2) := by
      unfold child
      fun_prop
    have hs : MeasurableSet {z : V × Direction | far ε v z.1 z.2} := by
      unfold far
      apply IsClosed.measurableSet
      apply isClosed_le
      · fun_prop
      · unfold child
        fun_prop
    have hgrad : Measurable (fun z : V × Direction => grad γ b v z.1 z.2) := by
      exact (hpow _ hsub).mul (hb.comp (hproject _ hsub))
    have heq :
        (fun z : V × Direction => goodWeight γ ε b g v z.1 z.2) =
          {z : V × Direction | far ε v z.1 z.2}.indicator
            (fun z => ENNReal.ofReal (grad γ b v z.1 z.2) *
              ENNReal.ofReal (g v * g (child ε v z.1 z.2))) := by
      funext z
      by_cases hz : far ε v z.1 z.2 <;> simp [goodWeight, Set.indicator, hz]
    rw [heq]
    exact (hgrad.ennreal_ofReal.mul
      (hgv.mul (hg.comp hc.measurable)).ennreal_ofReal).indicator hs
  · have hs : MeasurableSet (goodAngles ε) := by
      change MeasurableSet ({t : ℝ | |t| ≤ 1} ∩ {t : ℝ | 1/2 ≤ ε*t})
      apply MeasurableSet.inter
      · apply measurableSet_le <;> fun_prop
      · apply measurableSet_le <;> fun_prop
    have ha : Continuous (angleChange ε) := by
      unfold angleChange
      fun_prop
    have hw : Measurable (angleWeight ε b) := by
      exact (hb.comp ha.measurable).ennreal_ofReal.indicator hs
    have hu : Measurable (fun z : V × Direction => g z.1) :=
      hg.comp measurable_fst
    exact ((hpow _ hsub).ennreal_ofReal.mul
      (hgv.mul hu).ennreal_ofReal).mul (hw.comp (hproject _ hsub'))

end Matter
end

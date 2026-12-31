-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem bounded_local_rate (q : V → ℝ≥0∞) (g : Gas)
    (hq : Measurable q) (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (hb : ∀ v, q v ≤ K)
    (I : Set ℝ) :
    LocalRate volume (I ×ˢ univ) (fun p : ℝ × V => q p.2) (fun p => g p.2) := by
  constructor
  · exact ae_of_all _ fun p => ne_top_of_le_ne_top hK (hb p.2)
  · have hm : Measurable (fun p : ℝ × V => (q p.2).toReal / (1 + g p.2)) :=
      (hq.comp measurable_snd).ennreal_toReal.div
        (measurable_const.add (hg.comp measurable_snd))
    apply LocallyIntegrable.locallyIntegrableOn
    rw [locallyIntegrable_iff]
    intro s hs
    refine IntegrableOn.of_bound hs.measure_lt_top hm.aestronglyMeasurable K.toReal ?_
    refine ae_of_all _ fun p => ?_
    have hd : 1 ≤ 1 + g p.2 := le_add_of_nonneg_right (h0 p.2)
    have hn : 0 ≤ (q p.2).toReal / (1 + g p.2) :=
      div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hd)
    rw [Real.norm_of_nonneg hn]
    exact (div_le_self ENNReal.toReal_nonneg hd).trans (ENNReal.toReal_mono hK (hb p.2))

theorem angular_univ : angular univ = 1 := by
  simp only [angular, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · intro hzero
    have hne : (volume : Measure V).toSphere ≠ 0 := by
      apply Measure.toSphere_ne_zero
    apply hne
    apply Measure.ext
    intro s _
    change (volume : Measure V).toSphere s = 0
    exact le_antisymm ((measure_mono (subset_univ s)).trans hzero.le) bot_le
  · exact measure_ne_top _ _

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Avoidance
public import Matter.Proofs.AngularAverage

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem mid_mass {v w : V} (hne : v ≠ w) :
    angular {σ | mid v w σ} = ENNReal.ofReal (1/2:ℝ) := by
  let I := Icc (-(1/2):ℝ) (1/2)
  have hm : Measurable (project (v-w)) := by unfold project; fun_prop
  have he : {σ | mid v w σ} = project (v-w) ⁻¹' I := by
    ext σ
    change |project (v-w) σ| ≤ (1/2:ℝ) ↔ _
    exact abs_le
  have hsub : I ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
  rw [he,← Measure.map_apply hm measurableSet_Icc]
  have hmap : Measure.map (project (v-w)) angular =
      ENNReal.ofReal (1/2:ℝ) • (volume.restrict (Ioo (-1:ℝ) 1)) :=
    angular_marginal _ (sub_ne_zero.mpr hne)
  rw [hmap,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hsub]
  norm_num [I,Real.volume_Icc]

theorem band_mass {c z : ℝ} {Z : Set V} (hZ : MeasurableSet Z) (hc : 0 < c)
    (hz : 0 < z) (v : V)
    (hsep : ENNReal.ofReal (z/2) ≤ volume {w | w ∈ Z ∧ c ≤ ‖v-w‖})
    (hmid : ∀ w, v ≠ w → angular {σ | mid v w σ} = ENNReal.ofReal (1/2:ℝ)) :
    ENNReal.ofReal (z/4) ≤ partnerMeasure (bandSet Z c v) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let S := {w | w ∈ Z ∧ c ≤ ‖v-w‖}
  have hs : MeasurableSet S := hZ.inter (measurableSet_le (measurable_const (a := c))
    (show Measurable (fun w : V => ‖v-w‖) by fun_prop))
  have hm : MeasurableSet (bandSet Z c v) := by
    exact (hZ.preimage measurable_fst).inter
      ((measurableSet_le measurable_const
        (show Measurable (fun p : PartnerSpace => ‖v-p.1‖) by fun_prop)).inter
        (measurableSet_le (show Measurable (fun p : PartnerSpace => |project (v-p.1) p.2|)
          by unfold project; fun_prop) measurable_const))
  rw [partnerMeasure,Measure.prod_apply hm]
  calc
    _ = ENNReal.ofReal (1/2:ℝ) * ENNReal.ofReal (z/2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    _ ≤ ENNReal.ofReal (1/2:ℝ) * volume S := mul_le_mul_of_nonneg_left hsep bot_le
    _ = ∫⁻ _ in S, ENNReal.ofReal (1/2:ℝ) := (setLIntegral_const _ _).symm
    _ ≤ _ := by
      rw [← lintegral_indicator hs]
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ S
      · have hne : v ≠ w := sub_ne_zero.mp (norm_pos_iff.mp (hc.trans_le hw.2))
        rw [indicator_of_mem hw]
        apply le_of_eq
        refine (hmid w hne).symm.trans ?_
        congr 1
        ext σ
        exact ⟨fun h => ⟨hw.1,hw.2,h⟩,fun h => h.2.2⟩
      · rw [indicator_of_notMem hw]
        exact bot_le
end Matter
end

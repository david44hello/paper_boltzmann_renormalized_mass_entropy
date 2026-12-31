-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange
public import Matter.Proofs.Sphere
public import Matter.Proofs.AngularAverage

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem borel_angle {b : ℝ → ℝ} (hb : AngularCutoff b) :
    ∃ c : ℝ → ℝ, Measurable c ∧
      ∀ᵐ v : V, ∀ᵐ w : V, ∀ᵐ σ ∂angular,
        b (inner ℝ (v-w) σ.val / ‖v-w‖) = c (inner ℝ (v-w) σ.val / ‖v-w‖) := by
  have hm : AEMeasurable b (volume.restrict (Icc (-1 : ℝ) 1)) :=
    hb.2.1.aestronglyMeasurable.aemeasurable
  refine ⟨hm.mk b, hm.measurable_mk, ?_⟩
  have hle : volume.restrict (Ioo (-1 : ℝ) 1) ≤
      volume.restrict (Icc (-1 : ℝ) 1) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have heq : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), b t = hm.mk b t :=
    hm.ae_eq_mk.filter_mono (ae_mono hle)
  refine Eventually.of_forall fun v => ?_
  have hw : ∀ᵐ w : V, w ≠ v := by
    simp [ae_iff]
  filter_upwards [hw] with w hw
  have hne : v - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hφ : Continuous (fun σ : Direction => inner ℝ (v-w) σ.val / ‖v-w‖) := by
    apply Continuous.div_const
    fun_prop
  have hmap : ∀ᵐ t ∂Measure.map
      (fun σ : Direction => inner ℝ (v-w) σ.val / ‖v-w‖) angular,
      b t = hm.mk b t := by
    rw [angular_marginal (v-w) hne, ae_iff, Measure.smul_apply,
      smul_eq_mul, ae_iff.mp heq, mul_zero]
  exact ae_of_ae_map hφ.measurable.aemeasurable hmap

end Matter
end

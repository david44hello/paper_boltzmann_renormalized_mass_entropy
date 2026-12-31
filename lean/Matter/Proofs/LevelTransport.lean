-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LineRegularity
public import Matter.Proofs.LevelWeight
public import Matter.Proofs.LevelCost
public import Matter.Proofs.LevelRate

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem source_total (F : Trajectory) (J : ℤ) (T : ℝ) :
    rateTotal (levelSource F J) T = levels F T truncatedCost J := by
  unfold rateTotal levels truncatedCost
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases h : below (J+1) (slice (F t) x) v
  · have hh : F t (x,v) ≤ lineCeiling (J+1) v := (below_iff ..).mp h
    simp [levelSource,h,hh]
  · have hh : ¬ F t (x,v) ≤ lineCeiling (J+1) v := mt (below_iff (J+1) (slice (F t) x) v).mpr h
    simp [levelSource,h,hh]

private theorem level_lower (F : Trajectory) (J : ℤ) (T : ℝ) :
    levels F T lowerCount J ≤
    ∫⁻ t in Icc 0 T, ∫⁻ x, longitudinal (slice (levelGas F J t) x) ∂space circle := by
  refine lintegral_mono fun t => lintegral_mono fun x => lintegral_mono fun v =>
    lintegral_mono fun w => ?_
  split_ifs with h
  · have hv : F t (x,v) ≤ lineCeiling J v := (below_iff ..).mp h.1
    have hw : F t (x,w) ≤ lineCeiling J w := (below_iff ..).mp h.2
    simp only [slice,levelGas,min_eq_left hv,min_eq_left hw,le_rfl]
  exact zero_le

theorem level_transport (lin : LinearTraces) (bony : BonyCount) : TransportLevels := by
  intro M E hM hE
  obtain ⟨C,hc,bc⟩ := bony M E hM hE
  refine ⟨8*C, 9*C, by positivity, by positivity, ?_⟩
  intro F T ht sol hm he hd
  obtain ⟨A,hA,hupper⟩ := level_apriori sol hm he
  refine ⟨A,hA,?_⟩
  intro J
  refine ⟨hupper J,?_⟩
  have mn (t : ℝ) (h : t ∈ Icc 0 T) : ∀ᵐ p, 0 ≤ levelGas F J t p := by
    filter_upwards [sol.nonneg t h] with p hp
    exact le_min hp (ceiling_pos _ _).le
  have hv (i : ℤ) : Continuous (fun z : SpaceTime => lineCeiling i z.2.2) := by
    unfold lineCeiling
    apply Continuous.div continuous_const
    · fun_prop (disch := intros; positivity)
    · intro z; positivity
  have hmeas : AEStronglyMeasurable (Function.uncurry (levelGas F J))
      (volume.restrict (Icc 0 T ×ˢ univ)) :=
    (sol.measurable.aemeasurable.min (hv J).aemeasurable).aestronglyMeasurable
  have hq : AEMeasurable (levelSource F J) (volume.restrict (Icc 0 T ×ˢ univ)) := by
    have hs := nullMeasurableSet_le sol.measurable.aemeasurable
      (hv (J+1)).aemeasurable
    refine ((q_measurable_whole sol).indicator₀ hs).congr ?_
    filter_upwards with z
    simp only [indicator_apply,Function.uncurry,levelSource,mem_setOf_eq,qRate]
  have per (t : ℝ) (h : t ∈ Icc 0 T) : lifted circle (levelGas F J t) := by
    intro u hu
    filter_upwards [sol.periodicLift t h u hu] with p hp
    simp only [levelGas, hp]
  have hi (t : ℝ) (h : t ∈ Icc 0 T) : Integrable (levelGas F J t) (phase circle) := by
    have hv' : Continuous (fun p : Phase => lineCeiling J p.2) := by
      unfold lineCeiling
      apply Continuous.div continuous_const
      · fun_prop (disch := intros; positivity)
      · intro z; positivity
    refine (sol.integrable t h).mono'
      ((sol.integrable t h).aemeasurable.min hv'.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [nonnegative_on_phase (Ω := circle) (mn t h)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact min_le_left _ _
  have mass_le (t : ℝ) (h : t ∈ Icc 0 T) : totalMass circle (levelGas F J t) ≤ M :=
    (integral_mono (hi t h) (sol.integrable t h) (fun p => min_le_left _ _)).trans (hm t h)
  have energy_le (t : ℝ) (h : t ∈ Icc 0 T) :
      totalEnergy circle (levelGas F J t) ≤ ENNReal.ofReal E := by
    refine le_trans ?_ (he t h)
    apply lintegral_mono
    intro p
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
  have hstep := bc T ht _ _ hmeas hq per mn hi mass_le energy_le (cap_lines lin ht sol J)
  rw [source_total] at hstep
  have cost := low_cost_bound sol hd J (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper J))
  refine ((level_lower F J T).trans hstep).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl cost) zero_le).trans ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one ht,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc.le]
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_nonneg hc.le ht]

theorem crossing_from_inputs (lin : LinearTraces) (bony : BonyCount)
    (point : PointLevels) : LocalCrossing :=
  crossing_of_levels point (level_transport lin bony)

end Matter
end

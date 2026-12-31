-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.AlongProduct
public import Matter.Proofs.AtanMass
public import Matter.Proofs.ScalarTransport

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem uncut_limit {T : ℝ} (f Q a b : SpaceTime → ℝ)
    (hf : Integrable f (timePhase .whole 0 T)) (hQ : Integrable Q (timePhase .whole 0 T))
    (ha : Measurable a) (hb : Measurable b)
    (hfa : Integrable (fun z => f z * a z) (timePhase .whole 0 T))
    (hQb : Integrable (fun z => Q z * b z) (timePhase .whole 0 T))
    (he : ∀ n, (∫ z, massApprox n (f z) * a z +
      deriv (massApprox n) (f z) * (Q z * b z) ∂timePhase .whole 0 T) = 0) :
    (∫ z, f z * a z + Q z * b z ∂timePhase .whole 0 T) = 0 := by
  let u (n : ℕ) (z : SpaceTime) := massApprox n (f z) * a z +
    deriv (massApprox n) (f z) * (Q z * b z)
  have hlim : Tendsto (fun n => ∫ z, u n z ∂timePhase .whole 0 T) atTop
      (𝓝 (∫ z, f z * a z + Q z * b z ∂timePhase .whole 0 T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => |f z * a z| + |Q z * b z|) ?_ (hfa.abs.add hQb.abs) ?_ ?_
    · intro n
      have hm := (mass_approx n).1.1
      exact ((hm.continuous.comp_aestronglyMeasurable hf.1).mul ha.aestronglyMeasurable).add
        (((hm.continuous_deriv le_rfl).comp_aestronglyMeasurable hf.1).mul hQb.1)
    · intro n
      refine ae_of_all _ fun z => ?_
      unfold u
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right ((mass_approx n).2.2.1 _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) ((mass_approx n).2.2.2 _)
    · filter_upwards with z
      obtain ⟨h₁,h₂⟩ := mass_approx_limit (f z)
      simpa only [one_mul] using (h₁.mul_const (a z)).add (h₂.mul_const (Q z * b z))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall
    fun n => (he n).symm))

private theorem bounded_state {φ : State} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {G : SpaceTime → ℝ} {T : ℝ} (hi : Integrable G (timePhase .whole 0 T)) :
    Integrable (fun z => G z * φ z.2) (timePhase .whole 0 T) := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport φ) from hs).exists_bound_of_continuousOn
    hc.continuousOn
  refine bounded_factor hi (hc.measurable.comp measurable_snd) (C := max C 0) ?_
  refine ae_of_all _ fun z => ?_
  by_cases hz : φ z.2 = 0
  · exact (show |φ z.2| = 0 by simp [hz]).trans_le (le_max_right _ _)
  · exact (Real.norm_eq_abs _).symm.trans_le ((hC z.2 (subset_closure hz)).trans (le_max_left _ _))

/-- In the whole space one can remove the renormalization for every
compact product test as soon as the collision rate is integrable. -/
theorem full_test {B : Kernel} {F : Trajectory} {T : ℝ} (sol : Solution .whole B (Icc 0 T) F)
    (hq : Integrable (qRate B F) (timePhase .whole 0 T)) : fullTest F B T := by
  intro ρ hρ φ hd hc
  have hρ' := hρ.1.continuous_deriv (by simp [smoothOrder])
  have hf := density_integrable_time sol
  have hφ : Continuous (stream φ) := by
    have h := hd.continuous_fderiv (by simp [smoothOrder])
    exact h.clm_apply (continuous_snd.prodMk continuous_const)
  have hφc : HasCompactSupport (stream φ) := by
    have hb : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
    apply hb.mono
    intro p hp
    change fderiv ℝ φ p ≠ 0
    intro h
    exact hp (by simp [stream,h])
  let a := fun z : SpaceTime => deriv ρ z.1 * φ z.2 + ρ z.1 * stream φ z.2
  let b := fun z : SpaceTime => ρ z.1 * φ z.2
  have ha : Measurable a :=
    ((hρ'.comp continuous_fst).mul (hd.continuous.comp continuous_snd)).measurable.add
      ((hρ.1.continuous.comp continuous_fst).mul (hφ.comp continuous_snd)).measurable
  have hb : Measurable b :=
    ((hρ.1.continuous.comp continuous_fst).mul (hd.continuous.comp continuous_snd)).measurable
  have hfa : Integrable (fun z => Function.uncurry F z * a z) (timePhase .whole 0 T) := by
    refine ((bounded_state hd.continuous hc (time_factor hf hρ')).add
      (bounded_state hφ hφc (time_factor hf hρ.1.continuous))).congr ?_
    filter_upwards with z
    simp only [Pi.add_apply,a,mul_add,mul_assoc]
  have hqb : Integrable (fun z => qRate B F z * b z) (timePhase .whole 0 T) := by
    refine (bounded_state hd.continuous hc (time_factor hq hρ.1.continuous)).congr ?_
    filter_upwards with z
    exact mul_assoc _ _ _
  trans ∫ z, Function.uncurry F z * a z + qRate B F z * b z ∂timePhase .whole 0 T
  · apply integral_congr_ae
    filter_upwards with z
    simp only [a,b,Function.uncurry]
    ring
  apply uncut_limit _ _ _ _ hf hq ha hb hfa hqb
  intro n
  obtain ⟨hprod,hstream⟩ := time_product_test hρ hd hc
  have hmeas : timePhase .whole 0 T =
      (volume : Measure SpaceTime).restrict (Icc 0 T ×ˢ univ) := by
    change (volume.restrict (Icc 0 T)).prod (volume : Measure Phase) =
      ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hmeas]
  refine Eq.trans ?_ (sol.equation _ (mass_approx n).1 _ hprod)
  apply integral_congr_ae
  filter_upwards with z
  simp only [hstream,Function.uncurry,a,b,qRate]
  ring

end Matter
end

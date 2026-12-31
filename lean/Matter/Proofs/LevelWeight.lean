-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.DensityPoint
public import Matter.Proofs.SpatialMoments
public import Matter.Proofs.FirstMoment
public import Matter.Proofs.Exchange
public import Matter.Levels

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def levelKernel (v : V) := (1 + ‖v‖)^(-(7/2):ℝ)

private theorem mass_energy_dominates {g : Gas} (hi : Integrable g) (hk : kinetic g)
    (hp : ∀ᵐ v, 0 ≤ g v) :
    0 ≤ firstMoment g ∧ firstMoment g ≤ mass g + energy g := by
  have hu := (first_moment_bound _ hi hk hp).1
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hp] with v hv
    exact mul_nonneg (norm_nonneg _) hv
  unfold firstMoment mass energy
  rw [← integral_add hi hk]
  refine integral_mono_ae hu (hi.add hk) ?_
  filter_upwards [hp] with v hv
  change ‖v‖ * g v ≤ g v + ‖v‖^2 * g v
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right
    (show ‖v‖ ≤ 1 + ‖v‖^2 by nlinarith [sq_nonneg (‖v‖ - 1)]) hv

private theorem upperCost (J : ℤ) {g : Gas} (hi : Integrable g) (hk : kinetic g)
    (hp : ∀ᵐ v, 0 ≤ g v) :
    upperCount g J ≤ ENNReal.ofReal ((2:ℝ)^(J+1)) *
      ENNReal.ofReal (2*mass g + energy g) * ∫⁻ v, ENNReal.ofReal (levelKernel v) := by
  have : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  unfold upperCount
  refine lintegral_mono_ae ?_
  filter_upwards [hp] with v hv
  split_ifs with hl
  · have h1 := loss_scalar (γ := 1) zero_le_one le_rfl (fun _ => 1) zero_le_one
      (by intros; simp) hi (first_moment_bound g hi hk hp).1 hp v hv
    rw [ENNReal.ofReal_one, one_mul] at h1
    have hm : 0 ≤ mass g := integral_nonneg_of_ae hp
    obtain ⟨hj,hje⟩ := mass_energy_dominates hi hk hp
    have hn : 0 ≤ 2*mass g + energy g := by linarith
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc : (1+‖v‖)*mass g + firstMoment g ≤
        (1+‖v‖) * (2*mass g + energy g) := by
      nlinarith [mul_nonneg (norm_nonneg v) hj, norm_nonneg v]
    have hx : 0 < 1+‖v‖ := by positivity
    have he : (1+‖v‖)^(9/2:ℝ) * levelKernel v = (1+‖v‖) := by
      rw [levelKernel, ← Real.rpow_add hx, show (9/2:ℝ) + -(7/2) = 1 by norm_num, Real.rpow_one]
    have hw : 0 ≤ levelKernel v := by unfold levelKernel; positivity
    calc
      _ ≤ g v * ((1+‖v‖) * (2*mass g + energy g)) := mul_le_mul_of_nonneg_left hc hv
      _ = ((1+‖v‖)^(9/2:ℝ) * g v) * (2*mass g + energy g) * levelKernel v := by
        conv_lhs => rw [← he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hn) hw
  exact zero_le

private theorem upper_space (J : ℤ) {M E : ℝ} {g : State} (hi : Integrable g (phase circle))
    (hp : ∀ᵐ p, 0 ≤ g p) (hm : totalMass circle g ≤ M)
    (he : totalEnergy circle g ≤ ENNReal.ofReal E) :
    (∫⁻ x, upperCount (slice g x) J ∂space circle) ≤
      ENNReal.ofReal ((2:ℝ)^(J+1)) * (2 * ENNReal.ofReal M + ENNReal.ofReal E) *
      ∫⁻ v, ENNReal.ofReal (levelKernel v) := by
  have : SFinite (space circle) := by
    change SFinite ((volume : Measure V).restrict cube)
    infer_instance
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hu := (integral_energy hi hp hf).1
  have hmi : Integrable (fun x => mass (slice g x)) (space circle) :=
    hi.integral_prod_left
  have hei : Integrable (fun x => energy (slice g x)) (space circle) :=
    hu.integral_prod_left
  have hmass : (∫ x, mass (slice g x) ∂space circle) = totalMass circle g :=
    (integral_prod g hi).symm
  have heq : ENNReal.ofReal (∫ x, energy (slice g x) ∂space circle) = totalEnergy circle g := by
    have h : (∫ x, energy (slice g x) ∂space circle) =
        ∫ p : Phase, ‖p.2‖^2 * g p ∂phase circle := (integral_prod _ hu).symm
    rw [h]
    exact ofReal_integral_eq_lintegral_ofReal hu
      ((nonnegative_on_phase (Ω := circle) hp).mono fun p h => mul_nonneg (sq_nonneg _) h)
  have bound : (∫⁻ x, ENNReal.ofReal (2 * mass (slice g x) + energy (slice g x)) ∂space circle) ≤
      2 * ENNReal.ofReal M + ENNReal.ofReal E := by
    have hpos : ∀ᵐ x ∂space circle, 0 ≤ 2 * mass (slice g x) + energy (slice g x) := by
      filter_upwards [density_slices hi hp hf] with x hx
      have h₁ : 0 ≤ mass (slice g x) := integral_nonneg_of_ae hx.2.2
      have h₂ : 0 ≤ energy (slice g x) := integral_nonneg_of_ae
        (hx.2.2.mono fun v h => mul_nonneg (sq_nonneg _) h)
      positivity
    have hsum : Integrable (fun x => 2 * mass (slice g x) + energy (slice g x)) (space circle) :=
      (hmi.const_mul 2).add hei
    rw [← ofReal_integral_eq_lintegral_ofReal hsum hpos,
      integral_add (hmi.const_mul 2) hei, integral_const_mul, hmass]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (heq.trans_le he))
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    gcongr
  have hw : (∫⁻ v, ENNReal.ofReal (levelKernel v)) ≠ ⊤ := by
    have h : Integrable levelKernel := integrable_one_add_norm (by norm_num [V])
    exact ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_mono fun x => Real.ofReal_le_eNorm _)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (zero_le : 0 ≤ ENNReal.ofReal ((2:ℝ)^(J+1)))) zero_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ hw]
  refine lintegral_mono_ae ?_
  filter_upwards [density_slices hi hp hf] with x hx
  exact upperCost J hx.1 hx.2.1 hx.2.2

theorem level_apriori {M E : ℝ} {F : Trajectory} {T : ℝ}
    (sol : Solution circle hard (Icc 0 T) F)
    (hm : ∀ t ∈ Icc 0 T, totalMass circle (F t) ≤ M)
    (he : ∀ t ∈ Icc 0 T, totalEnergy circle (F t) ≤ ENNReal.ofReal E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ J : ℤ, levels F T upperCount J ≤ ENNReal.ofReal (A * (2:ℝ)^J) := by
  let K := ∫⁻ v, ENNReal.ofReal (levelKernel v)
  have hk : K ≠ ⊤ := by
    have h : Integrable levelKernel := integrable_one_add_norm (by norm_num [V])
    exact ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_mono fun x => Real.ofReal_le_eNorm _)
  let B := 2 * (2 * ENNReal.ofReal M + ENNReal.ofReal E) * K * volume (Icc 0 T)
  have hb : B ≠ ⊤ := by unfold B; finiteness
  refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro J
  have h : levels F T upperCount J ≤ ∫⁻ _ in Icc 0 T,
      ENNReal.ofReal ((2:ℝ)^(J+1)) * (2*ENNReal.ofReal M + ENNReal.ofReal E) * K := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact upper_space J (sol.integrable t ht) (sol.nonneg t ht) (hm t ht) (he t ht)
  refine h.trans_eq ?_
  rw [setLIntegral_const, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb,
    zpow_add₀ (by norm_num), zpow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  unfold B
  ring

end Matter
end

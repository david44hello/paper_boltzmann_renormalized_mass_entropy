-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Boundary
public import Matter.Proofs.BrickTranslate
public import Matter.Proofs.TileGradient
public import Matter.Proofs.TilePeriod
public import Matter.Proofs.TileSupport
public import Matter.Proofs.LiftIntegral
public import Matter.Proofs.StreamCutoff
public import Matter.Proofs.TestStream
public import Matter.Proofs.WholeStream
public import Matter.Proofs.StreamLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- The velocity cutoff and the spatial cutoff are at the same scale.
The streaming derivatives are then bounded independently of scale. -/
theorem whole_exhaustion (T : ℝ) (H K : SpaceTime → ℝ)
    (hi : Integrable H (timePhase .whole 0 T)) (hk : Integrable K (timePhase .whole 0 T))
    (eq : compactFlux T H K) :
    (∫ z, H z ∂timePhase .whole 0 T) = 0 := by
  obtain ⟨w,C,hC,hw,hlim⟩ := compact_cutoffs
  let φ := fun n => separableTest (w n) (w n)
  have hr (n : ℕ) := separable_smooth (hw n).1 (hw n).1 (hw n).2.1 (hw n).2.1
  refine stream_limit (φ := φ) (ψ := fun n => stream (φ n)) (C := 2*C) hi hk
    (fun n => ⟨(hr n).1.continuous.measurable,(hr n).2.2.1.measurable⟩) ?_ ?_ ?_
  · intro n p
    obtain ⟨hd,_,hb,hz,hf⟩ := hw n
    unfold φ
    rw [separated_stream hd hd]
    refine ⟨?_, stream_bound (by positivity) hC.le hf hb hz p.1 p.2⟩
    unfold separableTest
    rw [abs_mul]
    exact mul_le_one₀ (hb _) (abs_nonneg _) (hb _)
  · intro p
    filter_upwards [vanish_stream hlim p.1 p.2] with n hn
    unfold φ
    rw [separated_stream (hw n).1 (hw n).1]
    exact hn
  · intro n
    have h := eq (φ n) (hr n).1 (hr n).2.1
    change (∫ z, cutoffIntegrand H K (φ n) z ∂(volume.restrict (Icc 0 T)).prod
      (volume : Measure Phase)) = 0
    rw [← Measure.restrict_univ (μ := (volume : Measure Phase)), Measure.prod_restrict]
    exact h

private theorem tile_integrable {T : ℝ} {H K : SpaceTime → ℝ}
    (hi : Integrable H (timePhase (.box 3) 0 T)) (hk : Integrable K (timePhase (.box 3) 0 T))
    (hp : periodicOn T H) (hp' : periodicOn T K)
    {χ : Gas} (hd : ContDiff ℝ smoothOrder χ) (hc : HasCompactSupport χ) (k : Brick) :
    Integrable (fun z => cutoffIntegrand H K (separableTest tile χ) (shift (move k) z))
      (timePhase (.box 3) 0 T) := by
  obtain ⟨hd',hc',hs,hsc⟩ := separable_smooth tile_smooth.1 hd tile_smooth.2 hc
  have hz : Continuous (fun z => (shift (move k) z).2) := by unfold shift; fun_prop
  have aux {G : SpaceTime → ℝ} {φ : State}
      (hG : Integrable G (timePhase (.box 3) 0 T)) (hP : periodicOn T G)
      (hf : Continuous φ) (hb : HasCompactSupport φ) :
      Integrable (fun z => G (shift (move k) z) * φ (shift (move k) z).2)
        (timePhase (.box 3) 0 T) := by
    obtain ⟨C,hC⟩ := bounded_stream hf hb
    have hG' : Integrable (fun z => G (shift (move k) z)) (timePhase (.box 3) 0 T) :=
      hG.congr ((hP k).mono fun _ h => h.symm)
    exact bounded_factor hG' (hf.comp hz).measurable (C := C)
      (ae_of_all _ fun z => hC _)
  exact (aux hi hp hd'.continuous hc').add (aux hk hp' hs hsc)

theorem tile_balance {T : ℝ} {H K : SpaceTime → ℝ}
    (hi : Integrable H (timePhase (.box 3) 0 T)) (hk : Integrable K (timePhase (.box 3) 0 T))
    (hp : periodicOn T H) (hp' : periodicOn T K) (eq : compactFlux T H K)
    {χ : Gas} (hd : ContDiff ℝ smoothOrder χ) (hc : HasCompactSupport χ) :
    (∫ z, H z * χ z.2.2 ∂timePhase (.box 3) 0 T) = 0 := by
  have hs := separable_smooth tile_smooth.1 hd tile_smooth.2 hc
  have he := eq (separableTest tile χ) hs.1 hs.2.1
  have hz : ∀ z, z.2.1 ∉ bigBox → cutoffIntegrand H K (separableTest tile χ) z = 0 := by
    intro z h
    obtain ⟨hv,hv'⟩ := tile_vanishes _ h
    simp [cutoffIntegrand,separated_stream tile_smooth.1 hd,separableTest,hv,hv']
  rw [integrate_tiles brick_sets (fun k => shift_volume _ _ k rfl)
    (fun k => shift_embedding _) hz (tile_integrable hi hk hp hp' hd hc)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  have hmem : ∀ᵐ z ∂timePhase (.box 3) 0 T, z.2.1 ∈ cube := by
    have hm : MeasurableSet cube := by
      unfold cube
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i => (show Measurable (fun x : V => x i) by
        fun_prop) measurableSet_Ico
    change ∀ᵐ z ∂(volume.restrict (Icc 0 T)).prod ((volume.restrict cube).prod
      (volume : Measure V)), z.2.1 ∈ cube
    rw [← Measure.restrict_univ (μ := (volume : Measure V)), Measure.prod_restrict,
      Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (hm.prod MeasurableSet.univ))]
      with z h
    exact h.2.1
  filter_upwards [ae_all_iff.mpr hp,ae_all_iff.mpr hp',hmem] with z hH hK hx
  have ht := tile_sum hx
  have ha := ht.self_of_nhds
  have hb := tile_gradient tile_smooth.1 ht z.2.2
  simp only [cutoffIntegrand,hH,hK,separated_stream tile_smooth.1 hd]
  simp only [separableTest,shift,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ha,hb]
  ring

theorem box_exhaustion (T : ℝ) (H K : SpaceTime → ℝ)
    (hi : Integrable H (timePhase (.box 3) 0 T)) (hk : Integrable K (timePhase (.box 3) 0 T))
    (hp : periodicOn T H) (hp' : periodicOn T K) (eq : compactFlux T H K) :
    (∫ z, H z ∂timePhase (.box 3) 0 T) = 0 := by
  obtain ⟨w,_,_,hw,hlim⟩ := compact_cutoffs
  refine stream_limit (φ := fun n p => w n p.2) (ψ := fun _ _ => 0) (C := 0)
    hi hk (fun n => ⟨(hw n).1.continuous.measurable.comp measurable_snd,measurable_const⟩)
    (fun n p => ⟨(hw n).2.2.1 _,by simp⟩) ?_ ?_
  · intro p
    filter_upwards [hlim p.2] with n hn
    exact ⟨hn.1,rfl⟩
  · intro n
    simpa using tile_balance hi hk hp hp' eq (hw n).1 (hw n).2.1

theorem scalar_transport : TransportStep :=
  transport_of_boundary (zero_of_domains whole_exhaustion box_exhaustion)

end Matter
end

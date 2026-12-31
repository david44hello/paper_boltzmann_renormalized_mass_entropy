-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.AngularAverage
public import Matter.Proofs.DensityPoint
public import Matter.Proofs.FirstMoment
public import Matter.Proofs.SpatialMoments
public import Matter.Proofs.DensityTransport
public import Matter.Proofs.Implications

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-- Pointwise-in-time collision budget from the mass, cubic spatial density,
and kinetic energy. No equation or entropy assumption is used here. -/
def budget (g : State) (x : V) : ℝ :=
  mass (slice g x) + 2 * (mass (slice g x))^3 + energy (slice g x)

theorem count_slice {Ω : Region} {g : State} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (b : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ z : V, z ≠ 0 → (∫⁻ σ : Direction,
      ENNReal.ofReal (b (inner ℝ z σ.val / ‖z‖)) ∂angular) ≤ ENNReal.ofReal A)
    (hi : Integrable g (phase Ω)) (hp : ∀ᵐ p, 0 ≤ g p)
    (he : totalEnergy Ω g ≠ ⊤) :
    (∫⁻ p : Phase, collision (grad γ b) (slice g p.1) false p.2 ∂phase Ω) ≤
      ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (budget g x) ∂space Ω := by
  letI : SFinite (space Ω) := by cases Ω <;> simp only [space] <;> infer_instance
  let W := fun p : Phase => ENNReal.ofReal
    (g p * ((1 + ‖p.2‖) * mass (slice g p.1) + firstMoment (slice g p.1)))
  have wm : AEMeasurable W (phase Ω) :=
    density_majorant_measurable hi (integral_energy hi hp he).2
  have slices := density_slices hi hp he
  have hbound : (∫⁻ p : Phase, collision (grad γ b) (slice g p.1) false p.2 ∂phase Ω) ≤
      ∫⁻ p, ENNReal.ofReal A * W p ∂phase Ω := by
    refine lintegral_mono_ae ?_
    have good := (Measure.quasiMeasurePreserving_fst (μ := space Ω)
      (ν := (volume : Measure V))).ae slices
    filter_upwards [good, nonnegative_on_phase (Ω := Ω) hp] with p hp' hn
    obtain ⟨hs, ht, hu⟩ := hp'
    exact loss_scalar h0 h1 b ha hb hs (first_moment_bound _ hs ht hu).1 hu p.2 hn
  refine hbound.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  unfold phase
  rw [lintegral_prod _ wm]
  refine lintegral_mono_ae ?_
  filter_upwards [slices] with x hx
  exact loss_majorant_slice _ hx.1 hx.2.1 hx.2.2

theorem budget_const {Ω : Region} {F : Trajectory} (hs : Steady F) (t : ℝ) :
    budget (F t) =ᵐ[space Ω] budget (F 0) := by
  have hμ : space Ω ≤ (volume : Measure V) := by
    cases Ω
    · exact Measure.restrict_le_self
    · exact le_rfl
  have hh : F t =ᵐ[(volume : Measure V).prod volume] F 0 := hs t
  filter_upwards [ae_mono hμ (Measure.ae_ae_of_ae_prod hh)] with x hx
  have he : slice (F t) x =ᵐ[volume] slice (F 0) x := hx
  have hm : mass (slice (F t) x) = mass (slice (F 0) x) := integral_congr_ae he
  have hE : energy (slice (F t) x) = energy (slice (F 0) x) := by
    apply integral_congr_ae
    filter_upwards [he] with v hv
    simp only [hv]
  simp only [budget, hm, hE]

/-- The collision estimate of Corollary 7.1. -/
theorem cubic_count (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (F : Trajectory)
    (_ : valid (.box d)) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : AngularCutoff b)
    (sol : Solution (.box d) (grad γ b) univ F) (hs : Steady F)
    (he : totalEnergy (.box d) (F 0) ≠ ⊤)
    (hρ : MemLp (fun x => mass (slice (F 0) x)) 3 (space (.box d))) :
    number (.box d) (grad γ b) F 0 1 ≠ ⊤ := by
  let Ω := Region.box d
  have hI := sol.integrable 0 (mem_univ _)
  have hP := sol.nonneg 0 (mem_univ _)
  have hB : Integrable (budget (F 0)) (space Ω) :=
    density_integrable hI (integral_energy hI hP he).1 hρ
  let C := ∫⁻ x, ENNReal.ofReal (budget (F 0) x) ∂space Ω
  have hC : C ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB.hasFiniteIntegral.ne (lintegral_mono fun x => ?_)
    exact Real.ofReal_le_eNorm _
  obtain ⟨A, ha, hA⟩ := angular_bound b hb
  obtain ⟨E, hE⟩ := uniform_of_steady hs he
  have hbound (t : ℝ) :
      (∫⁻ p : Phase, collision (grad γ b) (slice (F t) p.1) false p.2 ∂phase Ω) ≤
        ENNReal.ofReal A * C := by
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t (mem_univ _))
    refine (count_slice h0 h1 b ha hA (sol.integrable t (mem_univ _))
      (sol.nonneg t (mem_univ _)) fin).trans_eq ?_
    congr 1
    exact lintegral_congr_ae ((budget_const (Ω := Ω) hs t).mono fun x hx => congrArg _ hx)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := volume.restrict (Icc (0:ℝ) 1)) hbound)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) (measure_ne_top _ _)

theorem corollary_7_1 (per : PeriodicTheorem) : CubicDensity := cubic_of_count per cubic_count

end Matter
end

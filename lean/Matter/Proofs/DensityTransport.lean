-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private lemma density_space_sfinite (Ω : Region) : SFinite (space Ω) := by
  cases Ω <;> unfold space <;> infer_instance

theorem density_steady {Ω : Region} {F : Trajectory}
    (hs : Steady F) (hρ : MemLp (fun x => mass (slice (F 0) x)) 3 (space Ω))
    (t : ℝ) : MemLp (fun x => mass (slice (F t) x)) 3 (space Ω) := by
  have hp : ∀ᵐ p ∂(volume : Measure V).prod (volume : Measure V), F t p = F 0 p :=
    hs t
  have hv : ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
      F t (x, v) = F 0 (x, v) :=
    Measure.ae_ae_of_ae_prod hp
  have hx : ∀ᵐ x ∂space Ω, ∀ᵐ v ∂(volume : Measure V),
      F t (x, v) = F 0 (x, v) := by
    cases Ω with
    | whole => exact hv
    | box d => exact ae_restrict_of_ae hv
  have hm : (fun x => mass (slice (F 0) x)) =ᵐ[space Ω]
      (fun x => mass (slice (F t) x)) := by
    filter_upwards [hx] with x h
    change (∫ v, F 0 (x, v)) = ∫ v, F t (x, v)
    symm
    apply integral_congr_ae
    exact h
  first
  | exact hρ.ae_eq hm
  | exact hρ.congr hm
  | exact (memLp_congr_ae hm).mp hρ

theorem density_integrable {Ω : Region} {g : State}
    (hi : Integrable g (phase Ω)) (he : Integrable (fun p : Phase => ‖p.2‖^2 * g p) (phase Ω))
    (hρ : MemLp (fun x => mass (slice g x)) 3 (space Ω)) :
    Integrable (fun x => mass (slice g x) + 2 * (mass (slice g x))^3 + energy (slice g x))
      (space Ω) := by
  letI : SFinite (space Ω) := density_space_sfinite Ω
  unfold phase at hi he
  have hm : Integrable (fun x => mass (slice g x)) (space Ω) :=
    hi.integral_prod_left
  have hen : Integrable (fun x => energy (slice g x)) (space Ω) :=
    he.integral_prod_left
  have hn : Integrable (fun x => ‖mass (slice g x)‖ ^ 3) (space Ω) := by
    apply MemLp.integrable_norm_pow <;> norm_num <;> exact hρ
  have hc : Integrable (fun x => (mass (slice g x)) ^ 3) (space Ω) := by
    refine hn.mono' ?_ ?_
    · have hpow : Measurable (fun y : ℝ => y ^ (3 : ℕ)) := by fun_prop
      exact (hpow.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      exact le_of_eq (norm_pow _ _)
  exact (hm.add (hc.const_mul 2)).add hen

open MeasureTheory.Measure in
private lemma density_aemeasurable_fst {μ : Measure V} [SFinite μ] {f : V → ℝ}
    (hf : AEMeasurable f μ) :
    AEMeasurable (fun p : Phase => f p.1) (μ.prod volume) := by
  change AEMeasurable (f ∘ (Prod.fst : Phase → V)) (μ.prod volume)
  apply hf.comp_quasiMeasurePreserving
  apply quasiMeasurePreserving_fst

theorem density_majorant_measurable {Ω : Region} {g : State}
    (hi : Integrable g (phase Ω)) (hj : Integrable (fun p : Phase => ‖p.2‖ * g p) (phase Ω)) :
    AEMeasurable (fun p : Phase => ENNReal.ofReal
      (g p * ((1 + ‖p.2‖) * mass (slice g p.1) + ∫ v, ‖v‖ * slice g p.1 v))) (phase Ω) := by
  letI : SFinite (space Ω) := density_space_sfinite Ω
  unfold phase at hi hj ⊢
  have hm : AEMeasurable (fun x => mass (slice g x)) (space Ω) :=
    hi.integral_prod_left.aestronglyMeasurable.aemeasurable
  have hv : AEMeasurable (fun x => ∫ v, ‖v‖ * slice g x v) (space Ω) :=
    hj.integral_prod_left.aestronglyMeasurable.aemeasurable
  have hw : AEMeasurable (fun p : Phase => 1 + ‖p.2‖) ((space Ω).prod volume) :=
    (measurable_const.add measurable_snd.norm).aemeasurable
  have hg := hi.aestronglyMeasurable.aemeasurable
  exact (hg.mul ((hw.mul (density_aemeasurable_fst hm)).add
    (density_aemeasurable_fst hv))).ennreal_ofReal

end Matter
end

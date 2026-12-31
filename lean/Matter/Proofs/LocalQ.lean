-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Position
public import Matter.Proofs.RateZero
public import Matter.Proofs.RenormIntegrable

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem local_count_equal {γ : ℝ} {b : ℝ → ℝ} (hb : AngularCutoff b)
    {g : Gas} (hg : Integrable g) (hp : ∀ᵐ v, 0 ≤ g v) :
    (∫⁻ v, collision (grad γ b) g true v) =
      ∫⁻ v, collision (grad γ b) g false v := by
  obtain ⟨c,hc,hb'⟩ := borel_angle hb
  let G := hg.aemeasurable.mk g
  have hG : Measurable G := hg.aemeasurable.measurable_mk
  have hpost := post_eventual (fun v => g v = G v) hg.aemeasurable.ae_eq_mk
  have hcong (f : Quad → ℝ≥0∞) :
      observe (grad γ b) g f = observe (grad γ c) G f := by
    apply lintegral_congr_ae
    filter_upwards [hb',hpost] with v hv h₁
    apply lintegral_congr_ae
    filter_upwards [hv,h₁] with w hw h₂
    apply lintegral_congr_ae
    filter_upwards [hw,h₂] with σ hσ h₃
    simp only [valuesAt,grad,hσ,h₃.1,h₃.2.1,h₃.2.2.1,h₃.2.2.2]
  have hr (gain : Bool) := observe_rate g (grad γ b) gain (fun _ => 1)
    (fun _ => ENNReal.one_ne_top) hp
  simp only [mul_one] at hr
  rw [← hr,← hr,hcong,hcong]
  have hm : Measurable (fun p => ENNReal.ofReal (incoming p)) := by unfold incoming; fun_prop
  exact observe_time γ c G _ hc hG hm

private theorem integrable_event {Ω : Region} {γ T : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution Ω (grad γ b) (Icc 0 T) F)
    (hn : number Ω (grad γ b) F 0 T ≠ ⊤) (k : Bool) :
    Integrable (fun z => (eventRate (grad γ b) F k z).toReal) (timePhase Ω 0 T) := by
  obtain ⟨ν,_,_,_,_,_,_,hν,hsy⟩ := symmetric_law hb sol le_rfl le_rfl
  have hpos := pair_law_positive hν (slice_nonnegative sol le_rfl le_rfl)
  have hi := incoming_integrable sol le_rfl le_rfl hn hν
  have hki : Integrable (productAt k) ν := by
    cases k
    · exact hi
    · exact pair_symmetric_size hsy hi
  have hkp : ∀ᵐ p ∂ν, 0 ≤ productAt k p := by
    filter_upwards [hpos] with p h
    cases k
    · exact mul_nonneg h.1 h.2.1
    · exact mul_nonneg h.2.2.1 h.2.2.2
  obtain ⟨hF,hr⟩ := rate_measurable sol le_rfl le_rfl
  have h := (rate_test_real (rate_law sol le_rfl le_rfl hν) k hki hkp
    hF (hr k) (fun _ => 1) measurable_const 1 (by simp)).1
  simpa only [mul_one] using h

private theorem event_integral {f : V → ℝ≥0∞} (hi : Integrable (fun v => (f v).toReal))
    (hf : ∀ᵐ v, f v ≠ ⊤) : (∫ v, (f v).toReal) = (∫⁻ v, f v).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hi.1]
  exact congrArg ENNReal.toReal (lintegral_congr_ae
    (hf.mono fun v hv => ENNReal.ofReal_toReal hv))

theorem slice_q_zero {γ T : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution .whole (grad γ b) (Icc 0 T) F)
    (hn : number .whole (grad γ b) F 0 T ≠ ⊤) :
    ∀ᵐ u ∂volume.restrict (Icc 0 T), ∀ᵐ x : V,
      (∫ v, Q (grad γ b) (slice (F u) x) v) = 0 := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hi (k : Bool) : ∀ᵐ u ∂μ, ∀ᵐ x : V, Integrable
      (fun v => (collision (grad γ b) (slice (F u) x) k v).toReal) := by
    have h : Integrable (fun z => (eventRate (grad γ b) F k z).toReal)
        (μ.prod ((volume : Measure V).prod volume)) := integrable_event hb sol hn k
    exact h.prod_right_ae.mono fun u hu => hu.prod_right_ae
  have hf (k : Bool) : ∀ᵐ u ∂μ, ∀ᵐ x : V, ∀ᵐ v,
      collision (grad γ b) (slice (F u) x) k v ≠ ⊤ := by
    have h : ∀ᵐ z ∂μ.prod ((volume : Measure V).prod volume),
        eventRate (grad γ b) F k z ≠ ⊤ :=
      ae_mono (timePhase_le (Ω := .whole) le_rfl le_rfl) (sol.rates k).1
    exact (Measure.ae_ae_of_ae_prod h).mono fun u hu => Measure.ae_ae_of_ae_prod hu
  filter_upwards [hi true,hi false,hf true,hf false,slice_nonnegative sol le_rfl le_rfl,
    ae_restrict_mem measurableSet_Icc] with u h₁ h₂ h₃ h₄ h₅ hu
  have hgu : Integrable (F u) ((volume : Measure V).prod volume) := sol.integrable u hu
  filter_upwards [h₁,h₂,h₃,h₄,h₅,hgu.prod_right_ae] with x a c d e hp hg
  unfold Q
  rw [integral_sub a c, event_integral a d, event_integral c e,
    local_count_equal (g := slice (F u) x) hb hg hp, sub_self]

theorem weighted_q_zero {γ T : ℝ} {b : ℝ → ℝ} {F : Trajectory}
    (hb : AngularCutoff b) (sol : Solution .whole (grad γ b) (Icc 0 T) F)
    (hn : number .whole (grad γ b) F 0 T ≠ ⊤) (W : Gas) (ρ : ℝ → ℝ)
    (hi : Integrable (fun z => qRate (grad γ b) F z * ρ z.1 * W z.2.1)
      (timePhase .whole 0 T)) :
    (∫ z, qRate (grad γ b) F z * ρ z.1 * W z.2.1 ∂timePhase .whole 0 T) = 0 := by
  have hi' : Integrable (fun z => qRate (grad γ b) F z * ρ z.1 * W z.2.1)
      ((volume.restrict (Icc 0 T)).prod ((volume : Measure V).prod volume)) := hi
  refine (integral_prod _ hi').trans ?_
  trans ∫ _u in Icc (0:ℝ) T, (0:ℝ)
  · apply integral_congr_ae
    filter_upwards [hi'.prod_right_ae, slice_q_zero hb sol hn] with u hu hq
    refine (integral_prod _ hu).trans ?_
    trans ∫ _x : V, (0:ℝ)
    · apply integral_congr_ae
      filter_upwards [hq] with x hx
      change (∫ v, Q (grad γ b) (slice (F u) x) v * ρ u * W x) = 0
      rw [integral_mul_const, integral_mul_const, hx, zero_mul, zero_mul]
    · simp
  · simp

end Matter
end

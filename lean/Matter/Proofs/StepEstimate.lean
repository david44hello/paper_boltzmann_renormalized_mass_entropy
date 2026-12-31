-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Thin

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b x y : ℝ} {f u : Profile}

lemma start_in (hab : a ≤ b) (v : V) : startAt a b v ∈ Icc a b := by
  unfold startAt
  split <;> simp [hab]

lemma end_in (hab : a ≤ b) (v : V) : endAt a b v ∈ Icc a b := by
  unfold endAt
  split <;> simp [hab]

lemma inject_le (a b : ℝ) (f : Profile) (x : ℝ) (v : V) :
    inject a b (frequency f) f x v ≤ f a v + f b v := by
  have h : survival (frequency f) x (startAt a b v) v ≤ 1 := by
    rw [survival, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (pathMass_nonneg (fun z => frequency_nn f z v) _ _)
      (abs_nonneg _))
  unfold inject
  refine (mul_le_of_le_one_right (zero_le : 0 ≤ f (startAt a b v) v) h).trans ?_
  unfold startAt
  split
  · exact le_add_of_nonneg_right zero_le
  · exact le_add_of_nonneg_left zero_le

set_option maxHeartbeats 400000 in
lemma test_step (h : Medium a b f) (hu : Borel u) (hx : x ∈ Icc a b)
    (φ : Cloud) (hφ : Measurable φ) (B : ℝ → ℝ≥0∞)
    (hb : ∀ y ∈ Icc a b,
      (∫⁻ v, tagged (f y) (u y) v *
        (φ v * ENNReal.ofReal (flightTime (depth (frequency f) x y) v))) ≤ B y) :
    (∫⁻ v, φ v * advance a b (frequency f) f u x v) ≤
    ((∫⁻ v, φ v * f a v) + (∫⁻ v, φ v * f b v)) + ∫⁻ y in Icc a b, B y := by
  let p : Profile := fun y => tagged (f y) (u y)
  let ν := frequency f
  have hp : Borel p := tagged_meas h.meas hu
  let G := fun v y => p y v * (φ v * ENNReal.ofReal (flightTime (depth ν x y) v))
  have h₁ := hp.comp measurable_swap
  simp only [Function.comp_def, Function.uncurry, Prod.fst_swap, Prod.snd_swap] at h₁
  have h₂ := (duration_meas h.meas.freq).comp (show Measurable (fun z : V × ℝ => ((x,z.2),z.1)) by fun_prop)
  simp only [Function.comp_def] at h₂
  have hG : Measurable (Function.uncurry G) := h₁.mul ((hφ.comp measurable_fst).mul h₂)
  have ha : Measurable (fun v => φ v * f a v) := hφ.mul (h.meas.at_x a)
  have hb' : Measurable (fun v => φ v * f b v) := hφ.mul (h.meas.at_x b)
  calc
    _ ≤ ∫⁻ v, (φ v * f a v + φ v * f b v) + (∫⁻ y in Icc a b, G v y) := by
      refine lintegral_mono fun v => ?_
      change φ v * (inject a b ν f x v + carry a b ν p x v) ≤ _
      rw [mul_add]
      apply add_le_add
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (inject_le a b f x v) zero_le
      · have hd := h₂.comp (show Measurable (fun y : ℝ => (v,y)) by fun_prop)
        simp only [Function.comp_def] at hd
        have hk : Measurable (fun y => p y v * ENNReal.ofReal (flightTime (depth ν x y) v)) :=
          (hp.at_v v).mul hd
        rw [carry, ← lintegral_const_mul _ hk]
        refine (lintegral_mono_set (uIcc_subset_Icc (start_in h.ordered v) hx)).trans_eq ?_
        exact lintegral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
    _ = ((∫⁻ v, φ v * f a v) + (∫⁻ v, φ v * f b v)) +
        ∫⁻ y in Icc a b, ∫⁻ v, G v y := by
      have hsum : Measurable (fun v => φ v * f a v + φ v * f b v) := ha.add hb'
      rw [lintegral_add_left hsum, lintegral_add_left ha, lintegral_lintegral_swap hG.aemeasurable]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hb)

lemma Thin.child_data (h : Thin a b f) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    pathMass (density f) x y ∈ Icc 0 1 ∧ Measurable (depth (frequency f) x y) := by
  refine ⟨⟨pathMass_nonneg (density_nn f) _ _,
    (pathMass_le h.dens_int (density_nn f) hx hy).trans h.light⟩,?_⟩
  have hv := (depth_meas h.meas.freq).comp (show Measurable (fun v : V => ((x,y),v)) by fun_prop)
  simpa only [Function.comp_def] using hv

lemma Thin.step_density (h : Thin a b f) (hu : Borel u) (hx : x ∈ Icc a b) :
    dens (advance a b (frequency f) f u x) ≤
      (dens (f a) + dens (f b)) +
        ∫⁻ y in Icc a b, dens (u y) * dens (f y) * interaction f x y := by
  have hs := test_step h.toMedium hu hx (fun _ => 1) measurable_const
    (fun y => dens (u y) * dens (f y) * interaction f x y) (by
      intro y hy
      obtain ⟨hm,hn⟩ := h.child_data hx hy
      simp only [one_mul]
      exact tagged_dens (h.meas.at_x y) (hu.at_x y) hm hn (h.triangle hx hy))
  simpa only [one_mul, dens] using hs

lemma Thin.step_moment (h : Thin a b f) (hu : Borel u) (hx : x ∈ Icc a b) :
    moment (advance a b (frequency f) f u x) ≤
      (moment (f a) + moment (f b)) +
        ∫⁻ y in Icc a b, (moment (u y) * dens (f y) + dens (u y) * moment (f y)) *
          interaction f x y := by
  exact test_step h.toMedium hu hx speed speed_meas _ (fun y hy =>
    tagged_moment (h.meas.at_x y) (hu.at_x y) (h.child_data hx hy).1
      (h.child_data hx hy).2 (h.triangle hx hy))

end Slab

end Matter
end

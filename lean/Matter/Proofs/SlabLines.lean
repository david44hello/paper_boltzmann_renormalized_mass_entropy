-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ScalarPositive
public import Matter.Proofs.IncomingCount

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b : ℝ} {f u : Profile} {v : V} {l : ℝ → ℝ}

def gainV (f u : Profile) (v : V) (x : ℝ) := (tagged (f x) (u x) v).toReal

structure Motion (a b : ℝ) (f u : Profile) (v : V) (l : ℝ → ℝ) : Prop where
  follows : Forward (v 0) (startAt a b v) (endAt a b v)
  equation : Moving (startAt a b v) (endAt a b v) (v 0)
    (fun z => frequency f z v) (gainV f u v) l
  finite : ∀ᵐ x ∂volume.restrict (Icc a b), tagged (f x) (u x) v ≠ ⊤
  initial : l (startAt a b v) = (f (startAt a b v) v).toReal
  initial_fin : f (startAt a b v) v ≠ ⊤

def Trace (a b : ℝ) (f : Profile) (v : V) :=
  ∃ l, Motion a b f f v l ∧
    (∀ᵐ x ∂volume.restrict (Icc a b), f x v = ENNReal.ofReal (l x)) ∧
    f (endAt a b v) v = ENNReal.ofReal (l (endAt a b v))

lemma segment (hab : a ≤ b) (v : V) : uIcc (startAt a b v) (endAt a b v) = Icc a b := by
  unfold startAt endAt
  split <;> simp [uIcc_of_le hab, uIcc_of_ge hab]

lemma flight_direction (hab : a ≤ b) (hv : v 0 ≠ 0) :
    Forward (v 0) (startAt a b v) (endAt a b v) := by
  unfold startAt endAt
  split_ifs with h
  · exact .inl ⟨h,hab⟩
  exact .inr ⟨lt_of_le_of_ne (le_of_not_gt h) hv,hab⟩

lemma Motion.positive (h : Motion a b f u v l) (hab : a ≤ b)
    (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ l x := by
  apply h.equation.nonneg h.follows (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  · rw [h.initial]
    exact ENNReal.toReal_nonneg
  · rwa [segment hab]

lemma Motion.step (h : Motion a b f u v l) (hm : Medium a b f)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ENNReal.ofReal (l x) = advance a b (frequency f) f u x v := by
  have hmem : x ∈ uIcc (startAt a b v) (endAt a b v) := (segment hm.ordered v).symm ▸ hx
  have hr : Measurable (fun z => frequency f z v) :=
    ((rate_meas hm.meas).at_v v).ennreal_toReal
  have H := (h.equation.restrict (uIcc_subset_uIcc_left hmem)).enn_formula
    (h.follows.left hmem) hr (fun z => frequency_nn f z v)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (by rw [h.initial]; exact ENNReal.toReal_nonneg)
  rw [H, h.initial, ENNReal.ofReal_toReal h.initial_fin]
  simp only [advance, Pi.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  apply lintegral_congr_ae
  have hs := uIcc_subset_Icc (start_in hm.ordered v) hx
  filter_upwards [h.finite.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with y hy
  rw [gainV, ENNReal.ofReal_toReal hy]
  rfl

lemma Motion.flux (h : Motion a b f u v l) (hm : Medium a b f) :
    ENNReal.ofReal |v 0| * ENNReal.ofReal (l (endAt a b v)) +
        (∫⁻ x in Icc a b, rate (f x) v * ENNReal.ofReal (l x)) =
      ENNReal.ofReal |v 0| * f (startAt a b v) v +
        ∫⁻ x in Icc a b, tagged (f x) (u x) v := by
  have H := h.equation.enn_balance h.follows (fun z => frequency_nn f z v)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (by rw [h.initial]; exact ENNReal.toReal_nonneg)
  rw [segment hm.ordered, h.initial, ENNReal.ofReal_toReal h.initial_fin] at H
  have he : (∫⁻ x in Icc a b, rate (f x) v * ENNReal.ofReal (l x)) =
      ∫⁻ x in Icc a b, ENNReal.ofReal (frequency f x v) * ENNReal.ofReal (l x) := by
    apply lintegral_congr_ae
    filter_upwards [hm.rate_ae v] with x hx
    rw [frequency, ENNReal.ofReal_toReal hx]
  rw [he,H]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [h.finite] with x hx
    rw [gainV, ENNReal.ofReal_toReal hx]

def Dominated (a b : ℝ) (u f : Profile) : Prop :=
  ∀ᵐ v : V, ∀ᵐ x ∂volume.restrict (Icc a b), u x v ≤ f x v

lemma Dominated.tag (h : Dominated a b u f) (hf : Borel f) (hu : Borel u) :
    ∀ᵐ v : V, ∀ᵐ x ∂volume.restrict (Icc a b), tagged (f x) (u x) v ≤ tagged (f x) (f x) v := by
  have hx : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ v : V, u x v ≤ f x v :=
    (Measure.ae_ae_comm (p := fun x v => u x v ≤ f x v)
      (measurableSet_le hu hf)).mpr h
  apply (Measure.ae_ae_comm (p := fun x v => tagged (f x) (u x) v ≤ tagged (f x) (f x) v)
    (measurableSet_le (tagged_meas hf hu) (tagged_meas hf hf))).mp
  filter_upwards [hx] with x hxx
  exact tagged_mono hxx

lemma generation_le (h : Medium a b f) (tr : ∀ᵐ v, Trace a b f v) (n : ℕ) :
    Dominated a b (generation a b f n) f := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => zero_le
  | succ n ih =>
    filter_upwards [tr, ih.tag h.meas (gen_meas a b h.meas n)] with v hv hv'
    obtain ⟨l,hl,he,_⟩ := hv
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with x hx hxx
    rw [hx,hl.step h x hxx]
    apply add_le_add le_rfl
    apply lintegral_mono_ae
    have hs := uIcc_subset_Icc (start_in h.ordered v) hxx
    filter_upwards [hv'.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with y hy
    exact mul_le_mul_of_nonneg_right hy zero_le

lemma incoming_le (h : Medium a b f) (tr : ∀ᵐ v, Trace a b f v) :
    Dominated a b (incoming a b f) f := by
  have H := ae_all_iff.mpr (generation_le h tr)
  filter_upwards [H] with v hv
  filter_upwards [ae_all_iff.mpr hv] with x hx
  exact iSup_le hx

end Slab

end Matter
end

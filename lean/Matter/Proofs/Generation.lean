-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Thin

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b : ℝ} {f : Profile}

def generation (a b : ℝ) (f : Profile) : ℕ → Profile
  | 0 => 0
  | n+1 => advance a b (frequency f) f (generation a b f n)

def incoming (a b : ℝ) (f : Profile) : Profile :=
  fun x v => ⨆ n, generation a b f n x v

theorem gen_meas (a b : ℝ) (hf : Borel f) (n : ℕ) : Borel (generation a b f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact advance_meas a b hf.freq hf ih

theorem incoming_meas (a b : ℝ) (hf : Borel f) : Borel (incoming a b f) := by
  unfold Borel incoming Function.uncurry
  exact Measurable.iSup (fun n => gen_meas a b hf n)

lemma tagged_order (f : Cloud) {u g : Cloud} (h : u ≤ g) : tagged f u ≤ tagged f g := by
  intro v
  exact lintegral_mono fun w => lintegral_mono fun σ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) zero_le) zero_le

lemma advance_order (a b : ℝ) (f : Profile) : Monotone (advance a b (frequency f) f) := by
  intro u g h x v
  exact add_le_add le_rfl (lintegral_mono fun y =>
    mul_le_mul_of_nonneg_right (tagged_order (f y) (h y) v) zero_le)

lemma gen_mono (a b : ℝ) (f : Profile) : Monotone (generation a b f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun x v => zero_le
  | succ n ih => exact advance_order a b f ih

lemma tagged_sup {F : Cloud} {U : ℕ → Cloud} (hF : Measurable F)
    (hm : ∀ n, Measurable (U n)) (ho : Monotone U) (v : V) :
    tagged F (fun z => ⨆ n, U n z) v = ⨆ n, tagged F (U n) v := by
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  let G := fun n w σ => speed (v-w) * (U n (left v w σ) * F (right v w σ))
  have hG (n : ℕ) : Measurable (Function.uncurry (G n)) := by
    have hl : Measurable (fun p : V × Direction => left v p.1 p.2) := by unfold left; fun_prop
    have hr : Measurable (fun p : V × Direction => right v p.1 p.2) := by unfold right; fun_prop
    have hs : Measurable (fun p : V × Direction => speed (v-p.1)) := by unfold speed; fun_prop
    exact hs.mul (((hm n).comp hl).mul (hF.comp hr))
  have hmono : Monotone G := fun _ _ h w σ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ho h _) zero_le) zero_le
  have hi (n : ℕ) : Measurable (fun w => ∫⁻ σ, G n w σ ∂angular) :=
    (hG n).lintegral_prod_right
  have hii : Monotone (fun n w => ∫⁻ σ, G n w σ ∂angular) := fun _ _ h w =>
    lintegral_mono (hmono h w)
  rw [← show (∫⁻ w, ⨆ n, ∫⁻ σ, G n w σ ∂angular) = ⨆ n, tagged F (U n) v from
    lintegral_iSup hi hii]
  apply lintegral_congr_ae
  filter_upwards with w
  have hσ (n : ℕ) : Measurable (G n w) := by
    have h := (hG n).comp (show Measurable (fun σ : Direction => (w,σ)) by fun_prop)
    simpa only [Function.comp_def, Function.uncurry] using h
  rw [← lintegral_iSup hσ (show Monotone (fun n => G n w) from fun _ _ h => hmono h w)]
  apply lintegral_congr_ae
  filter_upwards with σ
  rw [ENNReal.iSup_mul, ENNReal.mul_iSup]

theorem incoming_fixed (a b : ℝ) (hf : Borel f) (x : ℝ) (v : V) :
    incoming a b f x v = advance a b (frequency f) f (incoming a b f) x v := by
  let U := generation a b f
  let p := fun n y => tagged (f y) (U n y) v
  let D := fun y => ENNReal.ofReal (flightTime (depth (frequency f) x y) v)
  have hp (n : ℕ) : Measurable (p n) := (tagged_meas hf (gen_meas a b hf n)).at_v v
  have hd : Measurable D := by
    have h := (duration_meas hf.freq).comp
      (show Measurable (fun y : ℝ => ((x,y),v)) by fun_prop)
    simpa only [Function.comp_def, D] using h
  have ht (y : ℝ) : tagged (f y) (incoming a b f y) v = ⨆ n, p n y :=
    tagged_sup (U := fun n => U n y) (hf.at_x y) (fun n => (gen_meas a b hf n).at_x y)
      (fun _ _ h => gen_mono a b f h y) v
  have hm (n : ℕ) : Measurable (fun y => p n y * D y) := (hp n).mul hd
  have ho : Monotone (fun n y => p n y * D y) := fun _ _ h y =>
    mul_le_mul_of_nonneg_right (tagged_order _ (gen_mono a b f h y) v) zero_le
  have he : carry a b (frequency f) (fun y => tagged (f y) (incoming a b f y)) x v =
      ⨆ n, carry a b (frequency f) (fun y => tagged (f y) (U n y)) x v := by
    unfold carry
    simp_rw [ht, ENNReal.iSup_mul]
    exact lintegral_iSup hm ho
  change (⨆ n, U n x v) = inject a b (frequency f) f x v + _
  simp only [advance, Pi.add_apply, he, ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n with
    | zero => exact zero_le
    | succ n => exact le_iSup (fun k => advance a b (frequency f) f (U k) x v) n
  · exact iSup_le fun n => le_iSup (fun k => U k x v) (n+1)

end Slab

end Matter
end

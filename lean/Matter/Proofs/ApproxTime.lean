-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxUniform

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

theorem clock_tend {ι : Type*} {l : Filter ι} {n : ι → ℕ} {t : ι → ℝ} {x : ℝ}
    (g : Gas) (J : ℝ → ℝ) (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 x))
    (hp : ∀ᶠ i in l, 0 ≤ t i) :
    Tendsto (fun i => stamp (mesh g J (n i)) (t i)) l (𝓝 x) := by
  have hl := ht.sub ((mesh_tends g J).comp hn)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [hp] with i hi
    exact sub_le_iff_le_add.mpr (stamp_bounds (mesh_pos _ _ _) hi).2.2.le
  · exact hp.mono fun i hi => (stamp_bounds (mesh_pos _ _ _) hi).2.1

theorem time_bound {f : ℝ → ℝ} {T B s t : ℝ} (hi : IntegrableOn f (Icc 0 T))
    (hb : ∀ x ∈ Icc 0 T, |f x| ≤ B) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |(∫ x in Icc 0 s, f x) - ∫ x in Icc 0 t, f x| ≤ B * |s-t| := by
  have hi' (x : ℝ) (hx : x ∈ Icc 0 T) : IntervalIntegrable f volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl hx.2))
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs.1, ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_interval_sub_left (hi' s hs) (hi' t ht)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := B) (a := t) (b := s) fun x hx =>
    hb x ⟨(le_min ht.1 hs.1).trans hx.1.le,hx.2.trans (max_le ht.2 hs.2)⟩

def observation (φ : Gas) (μ : P) := ∫ v, φ v ∂(μ : Measure V)

theorem obs_cont {φ : Gas} {C : ℝ} (hf : Probe φ C) : Continuous (observation φ) := by
  obtain ⟨B,hb⟩ := hf.bounded
  exact FiniteMeasure.continuous_integral_of_continuous_of_norm_le B hf.cont hb

variable {φ g : Gas} {J : ℝ → ℝ} {C T : ℝ}

theorem obs_bound (hg : Initial g) (hj : Injection J) (hf : Probe φ C) (T : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, T ≤ n → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    let h := mesh g J n
    |observation φ (F g J n s) - observation φ (F g J n t)| ≤
        |φ 0 * (J (stamp h s) - J (stamp h t))| + B * |stamp h s - stamp h t| := by
  obtain ⟨B,_,hb⟩ := rates_bounded hg hj hf T
  refine ⟨B/2,fun n hn s hs t ht => ?_⟩
  let h := mesh g J n
  have hh := mesh_pos g J n
  have hmem (x : ℝ) (hx : x ∈ Icc 0 T) : stamp h x ∈ Icc 0 T :=
    ⟨(stamp_bounds hh hx.1).1,(stamp_bounds hh hx.1).2.1.trans hx.2⟩
  have hi := time_bound (rate_int g J φ n (hs.1.trans hs.2)) (hb n hn) (hmem s hs) (hmem t ht)
  dsimp only [observation]
  rw [(good_time hg hj hs hn).2.2,(good_time hg hj ht hn).2.2,
    stamp_sum hg hj hf hs.1 (hs.2.trans hn),stamp_sum hg hj hf ht.1 (ht.2.trans hn)]
  unfold h at hi
  have hJ := abs_le.mp (le_refl |φ 0 * (J (stamp (mesh g J n) s) - J (stamp (mesh g J n) t))|)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hi).1,hJ.1],by linarith only [(abs_le.mp hi).2,hJ.2]⟩

end Approx

end Matter
end

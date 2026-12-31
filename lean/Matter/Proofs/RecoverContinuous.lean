-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverPath

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem Solution.seq (h : Solution κ g J μ f) (ht : 0 ≤ t)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[Ici 0] t)) :
    ∀ᵐ v, Tendsto (fun n => f (u n) v) atTop (𝓝 (f t v)) := by
  have hh : 0 ≤ t+1 := by linarith
  have hl := hu.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ n in atTop, u n ∈ Icc 0 (t+1) := by
    filter_upwards [hu.eventually eventually_mem_nhdsWithin,
      hl.eventually (gt_mem_nhds (show t < t+1 by linarith))] with n hn hn'
    exact ⟨hn,le_of_lt hn'⟩
  have hu' : Tendsto u atTop (𝓝[Icc 0 (t+1)] t) := tendsto_nhdsWithin_iff.mpr ⟨hl,hev⟩
  have he : ∀ᵐ v, ∀ n, 0 ≤ u n → f (u n) v = path κ f v (u n) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 ≤ u n
    · exact (h.duhamel hn).mono (fun _ hv _ => hv)
    exact ae_of_all _ fun _ h' => (hn h').elim
  filter_upwards [h.path_ac hh,h.duhamel ht,he] with v hv htv hnv
  have hc := hv.1.continuousOn
  rw [uIcc_of_le hh] at hc
  rw [htv]
  exact ((hc t ⟨ht,by linarith⟩).tendsto.comp hu').congr'
    (hev.mono fun n hn => (hnv n hn.1).symm)

theorem Solution.l1 (h : Solution κ g J μ f) (ht : 0 ≤ t)
    (hj : ContinuousWithinAt J (Ici 0) t) :
    Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[Ici 0] t) (𝓝 0) := by
  have hm : Tendsto (fun s => ∫ v, min (f s v) (f t v)) (𝓝[Ici 0] t) (𝓝 (mass (f t))) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    unfold mass
    refine tendsto_integral_of_dominated_convergence (f t)
      (fun n => ((h.slice (u n)).min (h.slice t)).aestronglyMeasurable)
      (h.integrable ht) ?_ ?_
    · intro n
      apply ae_of_all
      intro v
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (h.nn _ _) (h.nn _ _))]
      exact min_le_right _ _
    filter_upwards [h.seq ht hu] with v hv
    simpa only [min_self] using hv.min (tendsto_const_nhds (x := f t v))
  have hj := hj.tendsto
  have hh := (((hj.const_add (mass g)).add_const (mass (f t))).sub (hm.const_mul 2))
  rw [← h.mass_eq ht,show mass (f t) + mass (f t) - 2 * mass (f t) = 0 by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hi := h.integrable (show 0 ≤ s from hs)
  have hj' := h.integrable ht
  rw [← h.mass_eq (show 0 ≤ s from hs)]
  unfold mass
  have ha : Integrable (fun v => f s v + f t v) := hi.add hj'
  have hc : Integrable (fun v => min (f s v) (f t v)) := by
    apply hj'.mono' ((h.slice s).min (h.slice t)).aestronglyMeasurable
    apply ae_of_all
    intro v
    simp only [Real.norm_eq_abs,abs_of_nonneg (le_min (h.nn s v) (h.nn t v)), min_le_right]
  have hb : Integrable (fun v => 2 * min (f s v) (f t v)) := hc.const_mul (2:ℝ)
  rw [← integral_add hi hj',← integral_const_mul,← integral_sub ha hb]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  dsimp only
  rcases le_total (f s v) (f t v) with hle|hle
  · rw [min_eq_left hle,abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · rw [min_eq_right hle,abs_of_nonneg (sub_nonneg.mpr hle)]; ring

end Recover

end Matter
end

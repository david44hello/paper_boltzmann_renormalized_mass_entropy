-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Source
public import Matter.Proofs.WeakMass
public import Matter.Proofs.FastParticles
public import Matter.Proofs.LocalRates

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem positive_energy {g : Gas} (hg : Initial g) : 0 < energy g := by
  have hn : ∀ᵐ v : V, 0 ≤ ‖v‖ ^ 2 * g v := by
    filter_upwards [hg.1] with v hv
    exact mul_nonneg (sq_nonneg _) hv
  have hi : Integrable (fun v : V => ‖v‖ ^ 2 * g v) := hg.2.2.2.2
  have he : 0 ≤ energy g := by
    unfold energy
    exact integral_nonneg_of_ae hn
  refine lt_of_le_of_ne he ?_
  intro hzero
  have hz : (fun v : V => ‖v‖ ^ 2 * g v) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hzero.symm
  have hne : ∀ᵐ v : V, v ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    change (volume : Measure V) {0} = 0
    rw [measure_singleton]
  have hgz : g =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz, hne] with v hv hv0
    change ‖v‖ ^ 2 * g v = 0 at hv
    exact (mul_eq_zero.mp hv).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0))
  have hm : mass g = 0 := by
    unfold mass
    rw [integral_congr_ae hgz, integral_zero]
  exact (ne_of_gt hg.2.2.2.1) hm

theorem weak_uniform_fast {A : ℝ → ℝ} {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V}
    (h : WeakSource A g J μ) (hg : Initial g) (hJ : Injection J) {T : ℝ} (ht : 0 ≤ T) :
    FastBand μ T := by
  have hJT : 0 ≤ J T := by
    calc
      0 = J 0 := hJ.2.2.symm
      _ ≤ J T := hJ.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hm : 0 < mass g + J T :=
    add_pos_of_pos_of_nonneg hg.2.2.2.1 hJT
  have he : 0 < energy g := positive_energy hg
  refine uniform_fast_particles μ (T := T) hm he ?_ ?_ ?_
  · intro t ht'
    have hmono : J t ≤ J T :=
      hJ.2.1 (mem_Ici.mpr ht'.1) (mem_Ici.mpr ht) ht'.2
    calc
      μ t univ = ENNReal.ofReal ((μ t).real univ) :=
        (ENNReal.ofReal_toReal (h.finite t ht'.1)).symm
      _ = ENNReal.ofReal (mass g + J t) := by rw [weak_mass h ht'.1]
      _ ≤ ENNReal.ofReal (mass g + J T) :=
        ENNReal.ofReal_le_ofReal (add_le_add le_rfl hmono)
  · intro t ht'
    exact h.energy_eq t ht'.1
  · exact h.tails T ht (energy g / 4) (div_pos he (by norm_num))

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LevelStep
public import Matter.Proofs.LevelMeas
public import Matter.Proofs.LevelFull
public import Matter.Proofs.LocalEntropy
public import Matter.Proofs.Measurable
public import Matter.Proofs.SteadyEnergy

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem integrate_levels {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d n : X → ℝ≥0∞} {w l : ℤ → X → ℝ≥0∞} {c : ℝ≥0∞} {k : ℕ}
    (hf : c ≠ ⊤) (hd : AEMeasurable d μ) (hl : ∀ j, AEMeasurable (l j) μ)
    (hm : ∀ x, Monotone (fun j => l j x))
    (point : ∀ᵐ x ∂μ, (n x ≤ c * d x + c * c * ⨆ i : ℕ, l i x) ∧
      ∀ J, w J x ≤ c * d x + c * c * upperTail k (fun j => l j x) J) :
    ((∫⁻ x, n x ∂μ) ≤ c * (∫⁻ x, d x ∂μ) + c * c * ⨆ i : ℕ, ∫⁻ x, l i x ∂μ) ∧
    ∀ J, (∫⁻ x, w J x ∂μ) ≤
      c * (∫⁻ x, d x ∂μ) + c * c * upperTail k (fun j => ∫⁻ x, l j x ∂μ) J := by
  have he (u : X → ℝ≥0∞) :
      (∫⁻ x, c * d x + c * c * u x ∂μ) = c * (∫⁻ x, d x ∂μ) + c * c * (∫⁻ x, u x ∂μ) := by
    have hcm : AEMeasurable (fun x => c * d x) μ := aemeasurable_const.mul hd
    rw [lintegral_add_left' hcm, lintegral_const_mul' _ _ hf,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top hf hf)]
  constructor
  · refine (lintegral_mono_ae (point.mono fun _ h => h.1)).trans_eq ?_
    rw [he (fun x => ⨆ i : ℕ, l i x)]
    rw [lintegral_iSup' (fun i : ℕ => hl i) (Eventually.of_forall fun x i j hij => hm x (Int.ofNat_le.mpr hij))]
  intro J
  refine (lintegral_mono_ae (point.mono fun _ h => h.2 J)).trans_eq ?_
  rw [he (fun x => upperTail k (fun j => l j x) J)]
  unfold upperTail
  have hmeas (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (decay i) * l (J+i+1+k) x) μ :=
    aemeasurable_const.mul (hl _)
  simp_rw [lintegral_tsum hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

def LevelRelation (n d c : ℝ≥0∞) (k : ℕ) (w l : ℤ → ℝ≥0∞) : Prop :=
  (n ≤ c * d + c * c * ⨆ i : ℕ, l i) ∧
    ∀ J, w J ≤ c * d + c * c * upperTail k l J

theorem from_point_levels (point : PointLevels) :
    ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ (F : Trajectory) (T : ℝ),
    Solution circle hard (Icc 0 T) F → EBound circle F (Icc 0 T) →
    FiniteLocalEntropy F T →
    LevelRelation (number circle hard F 0 T) (totalD circle hard F 0 T) (ENNReal.ofReal c) k
      (levels F T upperCount) (levels F T lowerCount) := by
  obtain ⟨c,k,hc,hpoint⟩ := point
  refine ⟨c,k,hc,?_⟩
  intro F T sol en he
  obtain ⟨E,hE⟩ := en
  have dmeas := diss_measurable one_cutoff sol
  rw [full_count_number sol]
  have lm (J : ℤ) := lower_meas sol J
  apply integrate_levels (w := fun j t => ∫⁻ x, upperCount (slice (F t) x) j ∂space circle)
    (l := fun j t => ∫⁻ x, lowerCount (slice (F t) x) j ∂space circle)
    ENNReal.ofReal_ne_top dmeas.1 (fun j => (lm j).1)
  · exact fun t _ _ h => lintegral_mono fun x => lower_mono _ h
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, dmeas.2,
    ae_all_iff.mpr (fun j => (lm j).2), he] with t ht hd hl he'
  apply integrate_levels (w := fun j x => upperCount (slice (F t) x) j)
    (l := fun j x => lowerCount (slice (F t) x) j)
    ENNReal.ofReal_ne_top hd.1 hl (fun x => lower_mono _)
  have hfin : totalEnergy circle (F t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t ht)
  filter_upwards [density_slices (sol.integrable t ht) (sol.nonneg t ht) hfin, he']
    with x hxe hxh
  obtain ⟨hi,hk,hp⟩ := hxe
  by_cases hdx : dissipation hard (slice (F t) x) = ⊤
  · have htop : ENNReal.ofReal c * dissipation hard (slice (F t) x) = ⊤ := by
      rw [hdx, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact ⟨le_trans (le_top.trans_eq htop.symm) le_self_add,
      fun J => le_trans (le_top.trans_eq htop.symm) le_self_add⟩
  obtain ⟨R,b,hb,hn,hlo,hhi⟩ := hpoint _ hp hi hk hxh hdx
  exact point_to_tail hb hn hlo hhi

end Matter
end

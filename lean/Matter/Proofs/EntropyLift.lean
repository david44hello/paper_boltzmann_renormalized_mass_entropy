-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.EtaDerivative
public import Matter.Proofs.EtaFormula
public import Matter.Proofs.EtaBounds
public import Matter.Proofs.FatouReal
public import Matter.Proofs.NegativePart
public import Matter.Proofs.SpatialGaussian
public import Matter.Proofs.SpatialMoments
public import Matter.Proofs.HBalance

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem negative_part_finite {Ω : Region} {g : State} (hi : Integrable g (phase Ω))
    (hp : ∀ᵐ p, 0 ≤ g p) (he : totalEnergy Ω g ≠ ⊤) (hx : PositionMoment Ω g) :
    DefinedH (phase Ω) (spatialLog g) := by
  refine defined_of_moment (phase Ω) g (confinement Ω) hi (nonnegative_on_phase hp)
    (Eventually.of_forall ?_) (weighted_integral Ω g (integral_energy hi hp he).1 hx)
    (gaussian_confinement Ω)
  intro p
  cases Ω <;> simp only [confinement] <;> positivity

theorem cut_integrable {Ω : Region} {g : State} (hi : Integrable g (phase Ω))
    (hp : ∀ᵐ p, 0 ≤ g p) (n : ℕ) :
    Integrable (fun p => etaPrim n (g p)) (phase Ω) := by
  have hc : Continuous (etaPrim n) := continuous_iff_continuousAt.mpr fun r =>
    (etaPrim_hasDerivAt n r).continuousAt
  refine (hi.const_mul (1+(n:ℝ))).mono' (hc.comp_aestronglyMeasurable hi.1) ?_
  filter_upwards [nonnegative_on_phase (Ω := Ω) hp] with p h
  simpa only [Real.norm_eq_abs] using eta_primitive_bound n (g p) h

theorem cut_eq (n : ℕ) (r : ℝ) (h : 0 ≤ r) : etaPrim n r = cutFormula n r :=
  eta_formula n r h

/-- The entropy primitives converge at any time slice with finite negative
part, including densities whose positive entropy integral is infinite. -/
theorem one_time {Ω : Region} {g : State} (hi : Integrable g (phase Ω))
    (hp : ∀ᵐ p, 0 ≤ g p) (hd : DefinedH (phase Ω) (spatialLog g)) :
    Tendsto (fun n => (cutH Ω n g : EReal)) atTop (𝓝 (H Ω g)) := by
  have hn := nonnegative_on_phase (Ω := Ω) hp
  have hm := cut_integrable hi hp
  have hl : ∀ᵐ p ∂phase Ω, Tendsto (fun n => etaPrim n (g p)) atTop (𝓝 (spatialLog g p)) := by
    filter_upwards [hn] with p h
    simp_rw [cut_eq _ _ h]
    exact eta_formula_limit _ h
  unfold H extendedH cutH
  split
  · rename_i hfin
    apply EReal.tendsto_coe.mpr
    refine tendsto_integral_of_dominated_convergence (fun p => g p + |spatialLog g p|)
      (fun n => (hm n).1) (hi.add hfin.abs) ?_ hl
    intro n
    filter_upwards [hn] with p h
    rw [Real.norm_eq_abs, cut_eq n _ h]
    exact (eta_formula_bounds n _ h).2
  · rename_i htop
    apply EReal.tendsto_coe_nhds_top_iff.mpr
    refine fatou_to_top (phase Ω) _ (spatialLog g) _ hm hd ?_ hl htop
    intro n
    filter_upwards [hn] with p h
    rw [cut_eq n _ h]
    exact neg_le_iff_add_nonneg.mp (eta_formula_bounds n _ h).1

theorem H_ne_bot (Ω : Region) (g : State) : H Ω g ≠ ⊥ := by
  unfold H extendedH
  split <;> simp

theorem cut_identity {Ω : Region} {B : Kernel} {F : Trajectory} {T : ℝ}
    (sol : Solution Ω B (Icc 0 T) F) (en : EBound Ω F (Icc 0 T))
    (pos : ∀ t ∈ Icc 0 T, PositionMoment Ω (F t))
    (balance : CutBalance Ω B F T) (lim : CollisionLimit Ω B F T) :
    HIdentity Ω B F T := by
  obtain ⟨E, he⟩ := en
  have conv (s : ℝ) (hs : s ∈ Icc 0 T) :=
    one_time (sol.integrable s hs) (sol.nonneg s hs)
      (negative_part_finite (sol.integrable s hs) (sol.nonneg s hs)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he s hs)) (pos s hs))
  intro s t hs hst ht
  refine entropy_add_limit (fun n => cutH Ω n (F s)) (fun n => cutH Ω n (F t))
    (H_ne_bot _ _) (conv s ⟨hs, hst.trans ht⟩) (conv t ⟨hs.trans hst, ht⟩) ?_
  simp_rw [balance s t hs hst ht]
  exact lim s t hs hst ht

end Matter
end

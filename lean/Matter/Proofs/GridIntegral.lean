-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Free

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private def gridMap : Lattice →+ Phase where
  toFun k := (grid k,0)
  map_zero' := by ext <;> simp [grid]
  map_add' i j := by ext <;> simp [grid]

private abbrev Γ := gridMap.range

private theorem grid_unique (x : V) :
    ∃! k : Lattice, grid k + x ∈ cube := by
  let k : Lattice := fun i => -⌊x i⌋
  refine ⟨k,?_,?_⟩
  · intro i
    change (↑(-⌊x i⌋) : ℝ) + x i ∈ Ico 0 1
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  · intro j hj
    ext i
    have h : (j i:ℝ) + x i ∈ Ico 0 1 := hj i
    have he : ⌊x i⌋ = -j i := by
      rw [Int.floor_eq_iff, Int.cast_neg]
      constructor <;> linarith [h.1,h.2]
    simp [k,he]

private theorem phase_domain {a : Phase → V} (ha : Continuous a)
    (he : ∀ k : Lattice, ∀ p, a (gridMap k + p) = grid k + a p) :
    IsAddFundamentalDomain Γ (a ⁻¹' cube) volume := by
  have hm : MeasurableSet cube := by
    unfold cube
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (show Measurable (fun x : V => x i) by
      fun_prop) measurableSet_Ico
  apply IsAddFundamentalDomain.mk' (ha.measurable hm).nullMeasurableSet
  intro p
  obtain ⟨k,hk,hku⟩ := grid_unique (a p)
  refine ⟨⟨gridMap k,k,rfl⟩,?_,?_⟩
  · change a (gridMap k + p) ∈ cube
    rwa [he]
  · rintro ⟨_,j,rfl⟩ hj
    change a (gridMap j + p) ∈ cube at hj
    rw [he] at hj
    exact Subtype.ext (congrArg gridMap (hku _ hj))

theorem periodic_trav_norm {g : State} (hp : latticePeriodic g)
    (t : ℝ) (hm : MeasurePreserving (trav t) volume volume)
    (he : MeasurableEmbedding (trav t)) :
    (∫⁻ p, ‖g (trav t p)‖ₑ ∂phase (.box 3)) =
      ∫⁻ p, ‖g p‖ₑ ∂phase (.box 3) := by
  let : Countable Γ := (Set.countable_range gridMap).to_subtype
  let : VAddInvariantMeasure Γ Phase volume :=
    ⟨fun k _ hs => ((measurePreserving_add_left volume (k : Phase).1).prod
      (measurePreserving_add_left volume (k : Phase).2)).measure_preimage hs.nullMeasurableSet⟩
  let S := cube ×ˢ (univ : Set V)
  have hS : IsAddFundamentalDomain Γ S volume := by
    have he : S = Prod.fst ⁻¹' cube := by ext p; simp [S]
    rw [he]
    exact phase_domain continuous_fst (fun _ _ => rfl)
  have hT : IsAddFundamentalDomain Γ (trav t '' S) volume := by
    let a : Phase → V := fun p => p.1 - t • p.2
    have heq : trav t '' S = a ⁻¹' cube := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        simpa [a,trav] using hq.1
      · intro h
        exact ⟨(a p,p.2),⟨h,mem_univ _⟩,by simp [trav,a]⟩
    rw [heq]
    refine phase_domain (by unfold a; fun_prop) ?_
    intro k p
    change grid k + p.1 - t • ((0:V) + p.2) = grid k + (p.1 - t • p.2)
    rw [zero_add,add_sub_assoc]
  have hv : phase (.box 3) = (volume : Measure Phase).restrict S := by
    change (volume.restrict cube).prod volume =
      ((volume : Measure V).prod volume).restrict (cube ×ˢ univ)
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  let F : Phase → ℝ≥0∞ := fun p => ‖g p‖ₑ
  rw [hv]
  refine (hm.setLIntegral_comp_emb he F S).trans ?_
  rw [hS.setLIntegral_eq_tsum F, hT.setLIntegral_eq_tsum' F S]
  refine tsum_congr fun k => ?_
  rw [inter_comm]
  apply lintegral_congr_ae
  apply ae_mono Measure.restrict_le_self
  have hper (j : Γ) : ∀ᵐ p, F p = F (j +ᵥ p) := by
    obtain ⟨j,k,rfl⟩ := j
    filter_upwards [hp k] with p h
    change ‖g p‖ₑ = ‖g (grid k + p.1, (0:V) + p.2)‖ₑ
    rw [zero_add, add_comm (grid k)]
    exact congrArg (fun x : ℝ => ‖x‖ₑ) h.symm
  exact hper (-k)
end Matter
end

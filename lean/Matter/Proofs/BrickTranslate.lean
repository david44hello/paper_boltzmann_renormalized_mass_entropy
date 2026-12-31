-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.SpatialCut
public import Matter.Proofs.Clip

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem shift_measurable_aux (a : V) : Measurable (shift a) := by
  have h : Measurable (fun z : SpaceTime => (z.1, z.2.1 + a, z.2.2)) :=
    measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add_const a).prodMk
        (measurable_snd.comp measurable_snd))
  exact h

private theorem shift_neg_shift_aux (a : V) (z : SpaceTime) :
    shift (-a) (shift a z) = z := by
  rcases z with ⟨t, x, v⟩
  simp [shift]

private theorem shift_shift_neg_aux (a : V) (z : SpaceTime) :
    shift a (shift (-a) z) = z := by
  rcases z with ⟨t, x, v⟩
  simp [shift]

private theorem shift_embedding_aux (a : V) : MeasurableEmbedding (shift a) := by
  let e : SpaceTime ≃ᵐ SpaceTime :=
    { toFun := shift a
      invFun := shift (-a)
      left_inv := shift_neg_shift_aux a
      right_inv := shift_shift_neg_aux a
      measurable_toFun := shift_measurable_aux a
      measurable_invFun := shift_measurable_aux (-a) }
  exact e.measurableEmbedding

/-- Translation in the position variable preserves the full volume. -/
private theorem shift_preserving_aux (a : V) :
    MeasurePreserving (shift a) (volume : Measure SpaceTime)
      (volume : Measure SpaceTime) := by
  have hf : shift a = Prod.map (id : ℝ → ℝ) (Prod.map (fun x : V => x + a) (id : V → V)) := by
    funext z
    rcases z with ⟨t, x, v⟩
    rfl
  have h1 := (measurePreserving_add_right (volume : Measure V) a).prod
    (MeasurePreserving.id (volume : Measure V))
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  rw [hf]
  exact h2

private theorem timePhase_box_aux (T : ℝ) :
    timePhase (.box 3) 0 T =
      (volume : Measure SpaceTime).restrict (cylinder T cube) := by
  change ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).prod
      (((volume : Measure V).restrict cube).prod (volume : Measure V)) =
    ((volume : Measure ℝ).prod ((volume : Measure V).prod (volume : Measure V))).restrict
      (Icc (0 : ℝ) T ×ˢ (cube ×ˢ (univ : Set V)))
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem shift_preimage_aux (T : ℝ) (k : Brick) :
    shift (move k) ⁻¹' cylinder T (cellBox k) = cylinder T cube := by
  ext z
  rcases z with ⟨t, x, v⟩
  first
    | (simp [shift, cylinder, cellBox]; done)
    | (change (t ∈ Icc (0 : ℝ) T ∧ (x + move k - move k ∈ cube ∧ v ∈ (univ : Set V))) ↔
          (t ∈ Icc (0 : ℝ) T ∧ (x ∈ cube ∧ v ∈ (univ : Set V)))
       rw [add_sub_cancel_right])

theorem shift_volume (a : V) (T : ℝ) (k : Brick) (ha : a = move k) :
    MeasurePreserving (shift a) (timePhase (.box 3) 0 T)
      ((volume : Measure SpaceTime).restrict (cylinder T (cellBox k))) := by
  subst ha
  rw [timePhase_box_aux, ← shift_preimage_aux T k]
  exact (shift_preserving_aux (move k)).restrict_preimage_emb
    (shift_embedding_aux (move k)) (cylinder T (cellBox k))

theorem shift_embedding (a : V) : MeasurableEmbedding (shift a) :=
  shift_embedding_aux a
end Matter
end

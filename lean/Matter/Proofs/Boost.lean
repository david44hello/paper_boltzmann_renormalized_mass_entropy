-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.GridIntegral
public import Matter.Proofs.Travel
public import Matter.Proofs.VelocityLimit

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem boost_preserve (Ω : Region) (a : V) : MeasurePreserving (boost a) (phase Ω) (phase Ω) := by
  let : SFinite (space Ω) := by cases Ω <;> simp only [space] <;> infer_instance
  exact (MeasurePreserving.id (space Ω)).prod (measurePreserving_add_right volume a)

theorem boost_embedding (a : V) : MeasurableEmbedding (boost a) := by
  have h : boost a = (Homeomorph.addRight (0,a) : Phase ≃ₜ Phase) := by
    ext p <;> simp [boost]
  rw [h]
  exact (Homeomorph.addRight (0,a) : Phase ≃ₜ Phase).measurableEmbedding

theorem repeat_trav {g : State} {P : ℝ} (h : ∀ᵐ p, g (trav P p) = g p) (n : ℕ) :
    ∀ᵐ p, g (trav ((n:ℝ)*P) p) = g p := by
  induction n with
  | zero => simp [trav]
  | succ n ih =>
    filter_upwards [(trav_preserve ((n:ℝ)*P)).quasiMeasurePreserving.ae h, ih] with p hp hp'
    have he : trav ((↑(n+1):ℝ)*P) p = trav P (trav ((n:ℝ)*P) p) := by
      simp [trav,add_mul,add_smul,add_assoc]
    rw [he, hp, hp']

theorem shift_error_integral {Ω : Region} {f : State} (hp : lifted Ω f)
    (t : ℝ) (b : V) :
    (∫⁻ p, ‖f (boost b (trav t p)) - f (trav t p)‖ₑ ∂phase Ω) =
      ∫⁻ p, ‖f (boost b p) - f p‖ₑ ∂phase Ω := by
  let err : State := fun p => f (boost b p) - f p
  cases Ω with
  | whole =>
    exact (trav_preserve t).lintegral_comp_emb (trav_embedding t) (fun p => ‖err p‖ₑ)
  | box d =>
    have hl : latticePeriodic f := fun k => hp (grid k) (fun i _ => ⟨k i,rfl⟩)
    have he : latticePeriodic err := by
      intro k
      have hs : MeasurePreserving (boost b) volume volume := boost_preserve .whole b
      filter_upwards [hl k,hs.quasiMeasurePreserving.ae (hl k)] with p h h'
      exact congrArg₂ (· - ·) h' h
    exact periodic_trav_norm he t (trav_preserve t) (trav_embedding t)

theorem drift_le_boost {Ω : Region} {f : State} (hf : Integrable f (phase Ω))
    (t : ℝ) (h : ∀ᵐ p, f (trav t p) = f p) (a b : V) (hab : a + t • b = 0) :
    (∫⁻ p, ‖f (drift a p) - f p‖ₑ ∂phase Ω) ≤
      (∫⁻ p, ‖f (boost b (trav t p)) - f (trav t p)‖ₑ ∂phase Ω) +
      ∫⁻ p, ‖f (boost b p) - f p‖ₑ ∂phase Ω := by
  have hb := (boost_preserve Ω b).lintegral_comp_emb (boost_embedding b)
    (fun p => ‖f (drift a p) - f p‖ₑ)
  rw [← hb]
  have hi := hf.aestronglyMeasurable.aemeasurable
  have hi' : AEMeasurable (fun p => ‖f (boost b p) - f p‖ₑ) (phase Ω) :=
    ((hi.comp_quasiMeasurePreserving (boost_preserve Ω b).quasiMeasurePreserving).sub hi).eNorm
  rw [← lintegral_add_right' _ hi']
  apply lintegral_mono_ae
  have hd : MeasurePreserving (drift a) volume volume :=
    (measurePreserving_add_right volume a).prod (MeasurePreserving.id volume)
  have hm : MeasurePreserving (boost b) volume volume := boost_preserve .whole b
  have hsub : phase Ω ≤ (volume : Measure Phase) := by
    change (space Ω).prod volume ≤ (volume : Measure V).prod volume
    refine Measure.prod_mono ?_ le_rfl
    cases Ω with
    | whole => exact le_rfl
    | box d => exact Measure.restrict_le_self
  apply ae_mono hsub
  filter_upwards [h,(hd.comp hm).quasiMeasurePreserving.ae h] with p hp₁ hp₂
  have he : trav t (drift a (boost b p)) = boost b (trav t p) := by
    simp only [trav,boost,drift,smul_add]
    congr 1
    calc
      _ = p.1 + t • p.2 + (a + t • b) := by abel
      _ = _ := by rw [hab,add_zero]
  change f (trav t (drift a (boost b p))) = f (drift a (boost b p)) at hp₂
  change ‖f (drift a (boost b p)) - f (boost b p)‖ₑ ≤
    ‖f (boost b (trav t p)) - f (trav t p)‖ₑ + ‖f (boost b p) - f p‖ₑ
  rw [← hp₂,he,hp₁]
  simp only [← eDist_eq_eNorm_sub]
  exact edist_triangle_right _ _ _

/-- A velocity shift by -a/(nP) becomes a spatial shift by a when
commuted through n periods. Only the velocity translation has to tend
to the identity in L¹. -/
theorem drift_zero {Ω : Region} {f : State} {P : ℝ}
    (hp : lifted Ω f) (hf : Integrable f (phase Ω)) (hP : 0 < P)
    (h : ∀ᵐ p, f (trav P p) = f p) (a : V) :
    (∫⁻ p, ‖f (drift a p) - f p‖ₑ ∂phase Ω) = 0 := by
  let b : ℕ → V := fun n => ((n:ℝ) * P)⁻¹ • (-a)
  have hlim : Tendsto b atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)*P) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hP
    simpa [b] using ht.inv_tendsto_atTop.smul_const (-a)
  have h₁ := (boost_norm_tendsto hf).comp hlim
  have h₂ := h₁.add h₁
  rw [add_zero] at h₂
  refine le_antisymm (ge_of_tendsto h₂ ?_) bot_le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ht : a + ((n:ℝ)*P) • b n = 0 := by
    have hn' : (n:ℝ)*P ≠ 0 := by positivity
    unfold b
    rw [smul_inv_smul₀ hn', add_neg_cancel]
  have he := drift_le_boost hf _ (repeat_trav h n) a (b n) ht
  rw [shift_error_integral hp] at he
  exact he

end Matter
end

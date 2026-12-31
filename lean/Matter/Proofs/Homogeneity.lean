-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Characteristics
public import Matter.Proofs.Boost
public import Matter.Proofs.ShiftConstant
public import Matter.Proofs.PeriodReduce

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem drift_invariant {Ω : Region} {f : State} {P : ℝ}
    (hp : lifted Ω f) (hf : Integrable f (phase Ω)) (hP : 0 < P)
    (h : ∀ᵐ p, f (trav P p) = f p) (a : V) :
    ∀ᵐ p, f (drift a p) = f p := by
  have hd : MeasurePreserving (drift a) volume volume :=
    (measurePreserving_add_right volume a).prod (MeasurePreserving.id volume)
  have hsub : phase Ω ≤ (volume : Measure Phase) := by
    cases Ω with
    | whole => exact le_rfl
    | box d => exact Measure.prod_mono Measure.restrict_le_self le_rfl
  let e : State := fun p => f (drift a p) - f p
  have hm : AEMeasurable e (phase Ω) :=
    (((measurable_lift hp hf).comp_quasiMeasurePreserving hd.quasiMeasurePreserving).mono_measure
      hsub).sub hf.aestronglyMeasurable.aemeasurable
  have hz := (lintegral_eq_zero_iff' hm.eNorm).mp (drift_zero hp hf hP h a)
  have h0 : ∀ᵐ p ∂phase Ω, e p = 0 := by
    filter_upwards [hz] with p hp
    simpa only [Pi.zero_apply,enorm_eq_zero] using hp
  suffices ∀ᵐ p, e p = 0 from this.mono fun _ h => sub_eq_zero.mp h
  cases Ω with
  | whole => exact h0
  | box d =>
    apply eq_lift_of_cube _ h0
    intro k
    have hk := periodic_grid hp k
    filter_upwards [hk,hd.quasiMeasurePreserving.ae hk] with p hh hh'
    have he : drift a (drift (grid k) p) = drift (grid k) (drift a p) := by
      simp [drift,add_right_comm]
    unfold e
    rw [he,hh',hh]

theorem spatially_constant {Ω : Region} {F : Trajectory} {P : ℝ}
    (hp : lifted Ω (F 0)) (hi : Integrable (F 0) (phase Ω)) (hP : 0 < P)
    (hr : Repeats F P) (ht : traces F P) :
    ∃ g, uniformGas F g := by
  have hz : F P =ᵐ[volume] F 0 := by simpa using hr 0
  have hv : ∀ᵐ p, F 0 (trav P p) = F 0 p := by
    filter_upwards [ht P ⟨hP.le,le_rfl⟩,(trav_preserve P).quasiMeasurePreserving.ae hz]
      with p h h'
    exact h'.symm.trans h
  obtain ⟨g,hg⟩ := drift_constant (measurable_lift hp hi) (drift_invariant hp hi hP hv)
  refine ⟨g,repeat_reduce hP hr ?_⟩
  intro t h
  filter_upwards [(trav_preserve (-t)).quasiMeasurePreserving.ae (ht t h),
    (trav_preserve (-t)).quasiMeasurePreserving.ae hg] with p hp hp'
  have he : trav t (trav (-t) p) = p := by simp [trav]
  rw [he] at hp
  exact hp.trans hp'

private theorem space_ne_zero (d : ℕ) : space (.box d) ≠ 0 := by
  let U : Set V := {x | ∀ i : Fin 3, x i ∈ Ioo (0:ℝ) 1}
  have ho : IsOpen U := by
    unfold U
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (show Continuous (fun x : V => x i) by fun_prop)
  have hn : U.Nonempty := ⟨WithLp.toLp 2 (fun _ : Fin 3 => (1/2 : ℝ)),fun _ =>
    (show (1/2 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num,by norm_num⟩)⟩
  have hu : U ⊆ cube := fun _ h i => ⟨(h i).1.le,(h i).2⟩
  exact mt Measure.restrict_eq_zero.mp (ne_of_gt ((ho.measure_pos volume hn).trans_le
    (measure_mono hu)))

theorem rigidity_of_maxwell (classify : MaxwellStep) : RigidityStep := by
  intro Ω γ b F P _ hb sol en hP hr _ hd
  obtain ⟨g,hg⟩ := spatially_constant (sol.periodicLift 0 trivial) (sol.integrable 0 trivial)
    hP hr (free_traces (restrict_univ sol P) hd)
  cases Ω with
  | whole =>
    have hi : Integrable (fun p : Phase => g p.2) :=
      (sol.integrable 0 trivial).congr (hg 0)
    exact Or.inl fun t => EventuallyEq.trans (hg t) (constant_vanish hi)
  | box d =>
    let : NeZero (space (.box d)) := ⟨space_ne_zero d⟩
    let : NeZero ((volume : Measure ℝ).restrict (Icc 0 P)) :=
      ⟨mt Measure.restrict_eq_zero.mp (by simp [Real.volume_Icc, hP])⟩
    obtain ⟨t,ht⟩ := hd.exists
    obtain ⟨E,hE⟩ := en
    have he := density_slices (sol.integrable t trivial) (sol.nonneg t trivial)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE t trivial))
    have hs : ∀ᵐ x ∂space (.box d), ∀ᵐ v, F t (x,v) = g v :=
      ae_mono Measure.restrict_le_self (Measure.ae_ae_of_ae_prod (hg t))
    obtain ⟨x,hx,hx',hx''⟩ := (ht.and (he.and hs)).exists
    have hF (u : ℝ) : F u =ᵐ[volume] fun p => slice (F t) x p.2 := by
      have h : ∀ᵐ p : Phase, g p.2 = slice (F t) x p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (show g =ᵐ[volume] slice (F t) x from
          (show slice (F t) x =ᵐ[volume] g from hx'').symm)
      exact EventuallyEq.trans (hg u) h
    rcases classify γ b _ hb hx'.1 hx'.2.1 hx'.2.2 hx with hz|⟨a,c,v,ha,hc,hm⟩
    · exact Or.inl fun u => (hF u).trans (Measure.quasiMeasurePreserving_snd.ae hz)
    · exact Or.inr ⟨by simp,a,c,v,ha,hc,fun u =>
        (hF u).trans (Measure.quasiMeasurePreserving_snd.ae hm)⟩

end Matter
end

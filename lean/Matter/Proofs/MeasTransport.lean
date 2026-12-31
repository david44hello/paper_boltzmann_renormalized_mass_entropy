-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Clip
public import Matter.Regularization
public import Matter.EntropyInputs
public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

private theorem meas_transfer_section {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {g : α × β → ℝ≥0∞} (hg : Measurable g) (a : α) :
    Measurable (fun b => g (a,b)) := by
  have hi : Measurable (fun b : β => (a,b)) := by fun_prop
  exact hg.comp hi

private theorem meas_transfer_outer {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ≥0∞} {p : α → Prop}
    (hg : Measurable g)
    (h : ∀ᵐ a ∂μ, f a = g a ∧ p a) :
    AEMeasurable f μ ∧ ∀ᵐ a ∂μ, p a := by
  have he : f =ᵐ[μ] g := h.mono fun _ ha => ha.1
  exact ⟨hg.aemeasurable.congr he.symm, h.mono fun _ ha => ha.2⟩

private theorem meas_transfer_step {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {g : α × β → ℝ≥0∞}
    (hg : Measurable g) (a : α) (φ : ℝ≥0∞ → ℝ≥0∞)
    {f : β → ℝ≥0∞} {p : β → Prop}
    (h : ∀ᵐ b ∂μ, f b = g (a,b) ∧ p b) :
    φ (∫⁻ b, f b ∂μ) = φ (∫⁻ b, g (a,b) ∂μ) ∧
      AEMeasurable f μ ∧ ∀ᵐ b ∂μ, p b := by
  have he : f =ᵐ[μ] (fun b => g (a,b)) := h.mono fun _ hb => hb.1
  exact ⟨congrArg φ (lintegral_congr_ae he),
    meas_transfer_outer (meas_transfer_section hg a) h⟩

theorem meas_transfer {Ω : Region} {B : Kernel} {F : Trajectory} {P : ℝ}
    (M : ℝ × V × V × V × Direction → ℝ≥0∞) (hM : Measurable M)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 P), ∀ᵐ x ∂space Ω, ∀ᵐ v, ∀ᵐ w, ∀ᵐ σ ∂angular,
      ENNReal.ofReal (B v w σ) * diss (F t (x,v) * F t (x,w))
        (F t (x,left v w σ) * F t (x,right v w σ)) = M (t,x,v,w,σ)) :
    DissMeasurable Ω B F P := by
  letI : SFinite (space Ω) := by
    cases Ω <;> simp only [space] <;> infer_instance
  letI : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb

  let R : ((((ℝ × V) × V) × V) × Direction) → ℝ × V × V × V × Direction :=
    fun q => (q.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.2, q.2)
  have hR : Measurable R := by
    unfold R
    fun_prop
  let N := M ∘ R
  have hN : Measurable N := hM.comp hR

  let S : ((ℝ × V) × V) × V → ℝ≥0∞ :=
    fun q => ∫⁻ σ, N (q,σ) ∂angular
  have hS : Measurable S := hN.lintegral_prod_right'

  let W : (ℝ × V) × V → ℝ≥0∞ :=
    fun q => ∫⁻ w : V, S (q,w)
  have hW : Measurable W := hS.lintegral_prod_right'

  let D : ℝ × V → ℝ≥0∞ :=
    fun q => (∫⁻ v : V, W (q,v)) / 4
  have hD : Measurable D := by
    have hV : Measurable (fun q : ℝ × V => ∫⁻ v : V, W (q,v)) :=
      hW.lintegral_prod_right'
    simp only [D, div_eq_mul_inv]
    exact hV.mul measurable_const

  have hT : Measurable (fun t : ℝ => ∫⁻ x, D (t,x) ∂space Ω) :=
    hD.lintegral_prod_right'

  unfold DissMeasurable
  refine meas_transfer_outer hT ?_
  filter_upwards [h] with t ht
  refine meas_transfer_step hD t id
    (f := fun x => dissipation B (slice (F t) x)) ?_
  filter_upwards [ht] with x hx
  let d := fun (v w : V) (σ : Direction) =>
    ENNReal.ofReal (B v w σ) * diss (F t (x,v) * F t (x,w))
      (F t (x,left v w σ) * F t (x,right v w σ))
  refine meas_transfer_step hW (t,x) (fun z => z / 4)
    (f := fun v => ∫⁻ w, ∫⁻ σ, d v w σ ∂angular) ?_
  filter_upwards [hx] with v hv
  refine meas_transfer_step hS ((t,x),v) id
    (f := fun w => ∫⁻ σ, d v w σ ∂angular) ?_
  filter_upwards [hv] with w hw
  have he : d v w =ᵐ[angular] (fun σ => N ((((t,x),v),w),σ)) := hw
  exact ⟨lintegral_congr_ae he,
    (meas_transfer_section hN (((t,x),v),w)).aemeasurable.congr he.symm⟩

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxStep

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

variable {μ : Measure V} [IsFiniteMeasure μ] {φ : Gas} {p : ℝ → ℝ} {j : ℝ}

def diff (φ : Gas) (x : Triple) := φ (v₃ x) + φ (v₄ x) - φ (v₁ x) - φ (v₂ x)

theorem before_int (hi : Integrable φ μ) :
    Integrable (φ ∘ v₁) (trials μ) ∧ Integrable (φ ∘ v₂) (trials μ) := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  exact ⟨(hi.comp_fst μ).comp_fst angular,(hi.comp_snd μ).comp_fst angular⟩

private theorem before_mean (hm : 0 < μ.real univ) (hi : Integrable φ μ) :
    (∫ x, (μ.real univ)⁻¹/2 * (φ (v₁ x) + φ (v₂ x)) ∂trials μ) = ∫ v, φ v ∂μ := by
  let : IsProbabilityMeasure angular := Exchange.instIsProbabilityMeasureSphereProb
  obtain ⟨hl,hr⟩ := before_int hi
  have h1 : Integrable (fun x => φ (v₁ x)) (trials μ) := hl
  have h2 : Integrable (fun x => φ (v₂ x)) (trials μ) := hr
  rw [integral_const_mul,integral_add h1 h2]
  unfold trials v₁ v₂
  rw [integral_fun_fst (fun x : Phase => φ x.1),integral_fun_fst (fun x : Phase => φ x.2),
    show angular.real univ = 1 from probReal_univ,one_smul,one_smul,integral_fun_fst,integral_fun_snd,smul_eq_mul]
  field_simp
  <;> ring

theorem step_formula (hp : Permit (μ.real univ) p) (hj : 0 ≤ j) (hf : Measurable φ)
    (hi : Integrable φ μ) (hl : Integrable (φ ∘ v₃) (trials μ))
    (hr : Integrable (φ ∘ v₄) (trials μ)) :
    Integrable φ (step μ p j) ∧
    (∫ v, φ v ∂step μ p j) = (∫ v, φ v ∂μ) + j * φ 0 +
      1/2 * ∫ x, p (speed x) * diff φ x ∂trials μ := by
  let ν := trials μ
  let a := inc (μ.real univ) p
  let b := out p
  obtain ⟨h1,h2⟩ := before_int hi
  obtain ⟨ha,hb⟩ := coeffs hp
  obtain ⟨i₁,t₁,e₁⟩ := part_eval ha meas₁ hf h1
  obtain ⟨i₂,t₂,e₂⟩ := part_eval ha meas₂ hf h2
  obtain ⟨i₃,t₃,e₃⟩ := part_eval hb meas₃ hf hl
  obtain ⟨i₄,t₄,e₄⟩ := part_eval hb meas₄ hf hr
  have ij : Integrable φ (ENNReal.ofReal j • Measure.dirac (0:V)) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  have ia := i₁.add_measure i₂
  have ib := i₃.add_measure i₄
  refine ⟨(ia.add_measure ib).add_measure ij,?_⟩
  let P := fun x => a x * φ (v₁ x) + a x * φ (v₂ x)
  let Q := fun x => b x * φ (v₃ x) + b x * φ (v₄ x)
  let H := fun x => (μ.real univ)⁻¹ / 2 * (φ (v₁ x) + φ (v₂ x))
  have iP : Integrable P ν := t₁.add t₂
  have iQ : Integrable Q ν := t₃.add t₄
  have iH : Integrable H ν := (h1.add h2).const_mul _
  have iPQ : Integrable (fun x => P x + Q x) ν := iP.add iQ
  have he : (fun x => p (speed x) * diff φ x) = fun x => 2 * ((P x + Q x) - H x) := by
    funext x
    dsimp [P,Q,H,diff,a,b,inc,out]
    ring
  have h0 : (∫ x, H x ∂ν) = ∫ v, φ v ∂μ := before_mean hp.pos hi
  have hz : (∫ x, p (speed x) * diff φ x ∂ν) =
      2 * (((∫ x, P x ∂ν) + ∫ x, Q x ∂ν) - ∫ v, φ v ∂μ) := by
    rw [he,integral_const_mul,integral_sub iPQ iH,integral_add iP iQ,h0]
  unfold ν P Q a b at hz
  rw [integral_add t₁ t₂, integral_add t₃ t₄] at hz
  unfold step
  dsimp only
  rw [integral_add_measure (ia.add_measure ib) ij,integral_add_measure ia ib,
    integral_add_measure i₁ i₂,integral_add_measure i₃ i₄,
    integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal hj,e₁,e₂,e₃,e₄,hz]
  ring

end Approx

end Matter
end

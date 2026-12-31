-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Generation
public import Matter.Proofs.Contract

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

variable {a b : ℝ} {f : Profile}

def endpoint (f : Profile) (x : ℝ) := dens (f x) ≠ ⊤ ∧ moment (f x) ≠ ⊤

private lemma quarter_le (D A B : ℝ≥0∞) (ha : A ≤ D+D) (hb : B ≤ D) :
    (A+B) * ENNReal.ofReal (1/4) ≤ D := by
  have hi := add_le_add ha (hb.trans (le_add_of_nonneg_right (zero_le : 0 ≤ D)))
  refine (mul_le_mul_of_nonneg_right hi (zero_le : 0 ≤ ENNReal.ofReal (1/4))).trans_eq ?_
  have he : ENNReal.ofReal (1/4) + ENNReal.ofReal (1/4) +
      (ENNReal.ofReal (1/4) + ENNReal.ofReal (1/4)) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1:ℝ)/4 + 1/4 + (1/4 + 1/4) = 1 by norm_num, ENNReal.ofReal_one]
  simp only [add_mul]
  rw [← mul_add, ← mul_add, he, mul_one]

theorem Thin.generation_bounds (h : Thin a b f) (ha : endpoint f a) (hb : endpoint f b) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ n : ℕ,
      (∀ x ∈ Icc a b, dens (generation a b f n x) ≤ A) ∧
      weighted a b f (generation a b f n) ≤ B := by
  let P := dens (f a) + dens (f b)
  let A := P + P
  let Q := (moment (f a) + moment (f b)) * (∫⁻ x in Icc a b, dens (f x))
  let C := A * (∫⁻ x in Icc a b, moment (f x))
  let D := Q + C
  have hp : P ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha.1,hb.1⟩
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hp,hp⟩
  have hq : Q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ha.2,hb.2⟩) h.total
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top hA h.first
  have hd : D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hq,hc⟩
  refine ⟨A,D+D,hA,ENNReal.add_ne_top.mpr ⟨hd,hd⟩,?_⟩
  intro n
  induction n with
  | zero => simp [generation,dens,weighted,moment]
  | succ n ih =>
    have hm := gen_meas a b h.meas n
    constructor
    · intro x hx
      refine (h.dens_contract hm ih.1 hx).trans (add_le_add le_rfl ?_)
      simpa only [add_zero] using quarter_le P A 0 le_rfl zero_le
    · refine (h.moment_contract hm ih.1).trans ?_
      exact add_le_add (le_add_of_nonneg_right zero_le)
        (quarter_le D _ C ih.2 (le_add_of_nonneg_left zero_le))

theorem incoming_density (a b : ℝ) (hf : Borel f) (x : ℝ) :
    dens (incoming a b f x) = ⨆ n, dens (generation a b f n x) :=
  lintegral_iSup (fun n => (gen_meas a b hf n).at_x x) (fun _ _ h => gen_mono a b f h x)

theorem incoming_moment (a b : ℝ) (hf : Borel f) (x : ℝ) :
    moment (incoming a b f x) = ⨆ n, moment (generation a b f n x) := by
  unfold moment incoming
  simp_rw [ENNReal.mul_iSup]
  have hm (n : ℕ) : Measurable (fun v => speed v * generation a b f n x v) :=
    speed_meas.mul ((gen_meas a b hf n).at_x x)
  exact lintegral_iSup hm (fun _ _ h v => mul_le_mul_of_nonneg_left (gen_mono a b f h x v) zero_le)

theorem incoming_weighted (a b : ℝ) (hf : Borel f) :
    weighted a b f (incoming a b f) = ⨆ n, weighted a b f (generation a b f n) := by
  unfold weighted
  simp_rw [incoming_moment a b hf, ENNReal.iSup_mul]
  have hm (n : ℕ) : Measurable (fun x => moment (generation a b f n x) * dens (f x)) :=
    (moment_meas (gen_meas a b hf n)).mul (density_meas hf)
  refine lintegral_iSup hm (fun m n h x => mul_le_mul_of_nonneg_right ?_ zero_le)
  exact lintegral_mono fun v => mul_le_mul_of_nonneg_left (gen_mono a b f h x v) zero_le

theorem Thin.incoming_finite (h : Thin a b f) (ha : endpoint f a) (hb : endpoint f b) :
    lossSum a b f (incoming a b f) ≠ ⊤ := by
  obtain ⟨A,B,hA,hB,bound⟩ := h.generation_bounds ha hb
  have hi := incoming_meas a b h.meas
  have hρ (x) (hx : x ∈ Icc a b) : dens (incoming a b f x) ≤ A := by
    rw [incoming_density _ _ h.meas]
    exact iSup_le fun n => (bound n).1 x hx
  have hw : weighted a b f (incoming a b f) ≤ B := by
    rw [incoming_weighted _ _ h.meas]
    exact iSup_le fun n => (bound n).2
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB,ENNReal.mul_ne_top hA h.first⟩) ?_
  refine le_trans ?_ ((load_bound h.meas hi hρ).trans (add_le_add hw le_rfl))
  exact lintegral_mono fun x => loss_le _ _ (h.meas.at_x x) (hi.at_x x)

end Slab

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.RecoverTestIntegrals
public import Matter.Proofs.RecoverContinuous

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Recover
open Approx

variable {κ : Model}

variable {g : Gas} {J : ℝ → ℝ} {μ : ℝ → Measure V} {f : Flow} {t T : ℝ}

theorem Solution.equation (h : Solution κ g J μ f) : HomEquation κ.B (Ici 0) f := by
  intro β hb φ hφ
  let K := Prod.snd '' tsupport φ
  have hk : IsCompact K := hφ.2.1.isCompact.image continuous_snd
  obtain ⟨R,hR,hbound⟩ := (hφ.2.1.isCompact.image continuous_fst).isBounded.exists_pos_norm_lt
  have hT (p) (hp : p ∈ tsupport φ) : p.1 < R :=
    (le_abs_self _).trans_lt (hbound p.1 (mem_image_of_mem _ hp))
  have hz (v) : φ (R,v) = 0 := image_eq_zero_of_notMem_tsupport
    (fun hp => lt_irrefl R (hT (R,v) hp))
  have hsup (p) (hp : p ∈ tsupport φ) : p ∈ Icc 0 R ×ˢ K :=
    ⟨⟨interior_subset (hφ.2.2 hp).1,(hT p hp).le⟩,mem_image_of_mem _ hp⟩
  have hout (p) (hp : p ∉ Icc 0 R ×ˢ K) : testEq κ f β φ p = 0 := by
    have hn : p ∉ tsupport φ := fun hs => hp (hsup p hs)
    simp [testEq,dt_zero hn,image_eq_zero_of_notMem_tsupport hn]
  have hfull (p) (hp : p ∉ Ici 0 ×ˢ (univ : Set V)) : testEq κ f β φ p = 0 :=
    hout p (fun hm => hp ⟨hm.1.1,mem_univ _⟩)
  change (∫ p in Ici 0 ×ˢ (univ : Set V), testEq κ f β φ p) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfull,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hi := h.test_int hb hφ hk hR
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm _ hi]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae (h.chain hR hb hφ hz))

theorem Solution.hom (h : Solution κ g J μ f) (hj : ContinuousOn J (Ici 0)) : HomSolution κ.B (Ici 0) f where
  measurable := h.joint.aestronglyMeasurable
  nonneg := fun t _ => ae_of_all _ (h.nn t)
  integrable := fun _ ht => h.integrable ht
  continuous := fun t ht => h.l1 ht (hj t ht)
  rates := h.rates
  equation := h.equation

end Recover

end Matter
end

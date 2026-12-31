-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.WideInverse
public import Matter.Proofs.BadVolume
public import Matter.Proofs.InverseDensity
public import Matter.Proofs.AngleBand
public import Matter.Proofs.SeparatedSet
public import Matter.Proofs.HighCut

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem bad_post {ε : ℝ} (he : ε = 1 ∨ ε = -1) {S : Set V}
    (hS : MeasurableSet S) (v : V) :
    partnerMeasure (badPost ε S v) ≤ (8:ℝ≥0∞)^3 * volume S := by
  refine bad_volume hS v ?_
  intro σ
  let A := {w | mid v w σ ∧ child ε v w σ ∈ S}
  let f := fun w => child ε v w σ
  have h : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 8 * dist (f x) (f y) :=
    fun x hx y hy => wide_inverse he v σ x hx.1 y hy.1
  have hi : InjOn f A := by
    intro x hx y hy hxy
    exact dist_eq_zero.mp (le_antisymm (by simpa [hxy] using h x hx y hy) dist_nonneg)
  let g := Function.invFunOn f A
  have hg : LeftInvOn g f A := hi.leftInvOn_invFunOn
  have hl : LipschitzOnWith 8 g (f '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx,hg hy]
    simpa using h x hx y hy
  have h₁ : A ⊆ g '' (f '' A) := fun x hx => ⟨f x,mem_image_of_mem _ hx,hg hx⟩
  have h₂ : f '' A ⊆ S := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
  have h₃ := inverse_density_image_le 8 (by norm_num) volume hl
  rw [show Module.finrank ℝ V = 3 by simp [V]] at h₃
  norm_num only [Nat.cast_ofNat] at h₃
  refine (measure_mono h₁).trans (h₃.trans ?_)
  norm_num
  exact mul_le_mul_of_nonneg_left (show volume (f '' A) ≤ volume S from measure_mono h₂) bot_le

theorem sparse_size {Z S : Set V} {z c : ℝ} (hz : 0 < z)
    (hZ : MeasurableSet Z) (hS : MeasurableSet S)
    (hsmall : volume S ≤ ENNReal.ofReal (z / 8192)) (hc : 0 < c) (v : V)
    (hsep : ENNReal.ofReal (z/2) ≤ volume {w | w ∈ Z ∧ c ≤ ‖v-w‖}) :
    ENNReal.ofReal (z/8) ≤ partnerMeasure (sparse Z S c v) := by
  let B := badPost 1 S v ∪ badPost (-1) S v
  have hm : ENNReal.ofReal (z/4) ≤ partnerMeasure (bandSet Z c v) :=
    band_mass hZ hc hz v hsep (fun _ => mid_mass)
  have hb : partnerMeasure B ≤ ENNReal.ofReal (z/8) := by
    have aux (ε : ℝ) (h : ε = 1 ∨ ε = -1) :
        partnerMeasure (badPost ε S v) ≤ ENNReal.ofReal (z/16) := by
      apply (bad_post h hS v).trans
      apply (mul_le_mul_of_nonneg_left hsmall bot_le).trans
      rw [show z/16 = 8^3 * (z/8192) by ring, ENNReal.ofReal_mul (by norm_num)]
      norm_num
    refine (measure_union_le _ _).trans ((add_le_add (aux 1 (Or.inl rfl))
      (aux (-1) (Or.inr rfl))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (by congr 1; ring)
  have hcu : bandSet Z c v ⊆ sparse Z S c v ∪ B := by
    intro p hp
    by_cases h : p ∈ B
    · exact Or.inr h
    · exact Or.inl ⟨hp,h⟩
  have hsum := hm.trans ((measure_mono hcu).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl hb)))
  rw [show z/4 = z/8+z/8 by ring, ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    (by simpa only [add_comm (partnerMeasure _)] using hsum)

end Matter
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.KernelSmall
public import Matter.Proofs.AdvanceMeas
public import Matter.Proofs.SlabMoment

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Slab

def density (f : Profile) (x : ℝ) := (dens (f x)).toReal
def frequency (f : Profile) (x : ℝ) (v : V) := (rate (f x) v).toReal

def weighted (a b : ℝ) (f u : Profile) :=
  ∫⁻ x in Icc a b, moment (u x) * dens (f x)
def interaction (f : Profile) (x y : ℝ) :=
  kernel (pathMass (density f) x y)

structure Medium (a b : ℝ) (f : Profile) : Prop where
  ordered : a ≤ b
  meas : Borel f
  total : (∫⁻ x in Icc a b, dens (f x)) ≠ ⊤
  first : (∫⁻ x in Icc a b, moment (f x)) ≠ ⊤

structure Thin (a b : ℝ) (f : Profile) : Prop extends Medium a b f where
  light : (∫ x in Icc a b, density f x) ≤ 1
  small : ∀ x ∈ Icc a b,
    (∫⁻ y in Icc a b, dens (f y) * interaction f x y) ≤ ENNReal.ofReal (1/4)

variable {a b x y : ℝ} {f : Profile}

lemma density_nn (f : Profile) (x : ℝ) : 0 ≤ density f x := ENNReal.toReal_nonneg
lemma frequency_nn (f : Profile) (x : ℝ) (v : V) : 0 ≤ frequency f x v := ENNReal.toReal_nonneg

lemma Borel.density (hf : Borel f) : Measurable (Slab.density f) :=
  (density_meas hf).ennreal_toReal

lemma Borel.freq (hf : Borel f) : Measurable (Function.uncurry (frequency f)) :=
  Measurable.ennreal_toReal (rate_meas hf)

lemma Borel.interact (hf : Borel f) : Measurable (Function.uncurry (interaction f)) :=
  kernel_meas.comp (pathMass_meas hf.density)

lemma interaction_symm (f : Profile) (x y : ℝ) :
    interaction f x y = interaction f y x := by
  unfold interaction
  rw [pathMass_symm]

lemma Medium.dens_ae (h : Medium a b f) :
    ∀ᵐ x ∂volume.restrict (Icc a b), dens (f x) ≠ ⊤ :=
  ae_lt_top (density_meas h.meas) h.total |>.mono fun _ hx => hx.ne

lemma Medium.dens_int (h : Medium a b f) : IntegrableOn (density f) (Icc a b) :=
  integrable_toReal_of_lintegral_ne_top (density_meas h.meas).aemeasurable h.total

lemma Medium.rate_bound (h : Medium a b f) (v : V) :
    (∫⁻ x in Icc a b, rate (f x) v) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (fun x => rate_le _ (h.meas.at_x x) v))
  rw [lintegral_add_left ((density_meas h.meas).const_mul _),
    lintegral_const_mul _ (density_meas h.meas)]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.total,h.first⟩

lemma Medium.rate_ae (h : Medium a b f) (v : V) :
    ∀ᵐ x ∂volume.restrict (Icc a b), rate (f x) v ≠ ⊤ :=
  ae_lt_top ((rate_meas h.meas).at_v v) (h.rate_bound v) |>.mono fun _ hx => hx.ne

lemma Medium.freq_int (h : Medium a b f) (v : V) :
    IntegrableOn (fun x => frequency f x v) (Icc a b) :=
  integrable_toReal_of_lintegral_ne_top ((rate_meas h.meas).at_v v).aemeasurable (h.rate_bound v)

lemma Medium.triangle (h : Medium a b f) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (v w : V) : pathMass (density f) x y * ‖v-w‖ ≤
      depth (frequency f) x y v + depth (frequency f) x y w := by
  have hl := uIcc_subset_Icc hx hy
  have hi := (h.freq_int v).mono_set hl
  have hj := (h.freq_int w).mono_set hl
  unfold depth pathMass
  rw [← integral_mul_const, ← integral_add hi hj]
  refine integral_mono_ae ((h.dens_int.mono_set hl).mul_const _) (hi.add hj) ?_
  have hle := ae_mono (Measure.restrict_mono hl (le_refl (volume : Measure ℝ)))
  filter_upwards [(h.rate_ae v).filter_mono hle,(h.rate_ae w).filter_mono hle] with z hv hw
  have hz := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv,hw⟩)
    (rate_triangle (f z) (h.meas.at_x z) v w)
  rw [ENNReal.toReal_mul, speed, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hv hw] at hz
  exact hz

theorem thin_limit :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ℝ) (f : Profile), Medium a b f →
      (∫ x in Icc a b, density f x) ≤ δ → Thin a b f := by
  obtain ⟨δ,hδ,hu,hs⟩ := small_kernel
  refine ⟨δ,hδ,?_⟩
  intro a b f h hl
  refine ⟨h,hl.trans hu,fun x hx => ?_⟩
  refine le_trans ?_ (hs a b (density f) h.dens_int (density_nn f) hl x hx)
  apply lintegral_mono_ae
  filter_upwards [h.dens_ae] with y hy
  simp only [density, ENNReal.ofReal_toReal hy, interaction, le_rfl]

end Slab

end Matter
end

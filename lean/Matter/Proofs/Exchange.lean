-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Defs

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## Exchange of incoming and outgoing velocities

Adapted from the proof of the collision symmetry for hard spheres in a slab.
The unnormalized kernel weight here is the relative speed.
-/
namespace Exchange
noncomputable def sphereArea : Measure Direction :=
  (volume : Measure V).toSphere

/-- Uniform probability measure `dσ` on `𝕊²` (total mass `1`). -/
noncomputable def sphereProb : Measure Direction :=
  (sphereArea Set.univ)⁻¹ • sphereArea
noncomputable def vPost (v w σ : V) : V :=
  (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ

/-- Post-collisional partner velocity `w' = (v + w)/2 - (|v - w|/2) σ`. -/
noncomputable def wPost (v w σ : V) : V :=
  (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ
lemma sphereArea_univ_ne_zero : sphereArea Set.univ ≠ 0 := by
  unfold sphereArea
  rw [Measure.toSphere_apply_univ]
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : V) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  exact mul_ne_zero (by simp) (ne_of_gt hpos)

lemma sphereArea_univ_ne_top : sphereArea Set.univ ≠ ⊤ := by
  unfold sphereArea
  exact measure_ne_top _ _

instance instIsFiniteMeasureSphereArea : IsFiniteMeasure sphereArea :=
  ⟨lt_top_iff_ne_top.mpr sphereArea_univ_ne_top⟩

instance instIsProbabilityMeasureSphereProb : IsProbabilityMeasure sphereProb where
  measure_univ := by
    unfold sphereProb
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sphereArea_univ_ne_zero
      sphereArea_univ_ne_top]

theorem collision_exchange_lintegral
    (F : V → V → V → V → ℝ≥0∞)
    (hF : Measurable (fun p : (V × V) × (V × V) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
      ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) := by
  -- Express any integral of this form in center-of-mass `(c, r, ω, σ)` coordinates:
  -- `v = c + (r/2) ω`, `w = c - (r/2) ω`, `v' = c + (r/2) σ`, `w' = c - (r/2) σ`.
  have hrewrite : ∀ (G : V → V → V → V → ℝ≥0∞),
      Measurable (fun p : (V × V) × (V × V) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction,
        ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
      (sphereArea Set.univ)⁻¹ *
        ∫⁻ c : V, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
          (∫⁻ ω : Direction, ∫⁻ σ : Direction,
            G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
              (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
            ∂sphereArea ∂sphereArea) := by
    intro G hG
    have hG_meas : Measurable (fun p : (V × V) × Direction =>
        ENNReal.ofReal ‖p.1.1 - p.1.2‖ *
          G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (V × V) × Direction => ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
        fun_prop
      have h2 : Measurable (fun p : (V × V) × Direction =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG.comp h2)
    -- Step 1: For fixed `v`, substitute `u = v - w` (`w = v - u`)
    have hstep1 : ∀ v : V,
        (∫⁻ w : V, ∫⁻ σ : Direction,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
        ∫⁻ u : V, ∫⁻ σ : Direction,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb := by
      intro v
      rw [← lintegral_sub_left_eq_self (fun w : V => ∫⁻ σ : Direction,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) v]
      congr 1; ext u; simp
    simp_rw [hstep1]
    -- Step 2: Swap `v` and `u`
    have hmeas_vu : Measurable (fun p : V × V => ∫⁻ σ : Direction,
        ENNReal.ofReal ‖p.2‖ *
          G p.1 (p.1 - p.2) (vPost p.1 (p.1 - p.2) σ.1) (wPost p.1 (p.1 - p.2) σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (V × V) × Direction =>
          ENNReal.ofReal ‖p.1.2‖ *
            G p.1.1 (p.1.1 - p.1.2)
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1)
              (wPost p.1.1 (p.1.1 - p.1.2) p.2.1)) := by
        have h1 : Measurable (fun p : (V × V) × Direction => ENNReal.ofReal ‖p.1.2‖) := by fun_prop
        have h2 : Measurable (fun p : (V × V) × Direction =>
            ((p.1.1, p.1.1 - p.1.2),
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1, wPost p.1.1 (p.1.1 - p.1.2) p.2.1))) := by
          unfold vPost wPost; fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_vu.aemeasurable]
    -- Step 3: For fixed `u`, substitute `v = c + (1/2) • u`
    have hstep3 : ∀ u : V,
        (∫⁻ v : V, ∫⁻ σ : Direction,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb) =
        ∫⁻ c : V, ∫⁻ σ : Direction,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb := by
      intro u
      rw [← lintegral_add_right_eq_self (fun v : V => ∫⁻ σ : Direction,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb)
          ((1 / 2 : ℝ) • u)]
      congr 1; ext c
      have h1 : c + (1 / 2 : ℝ) • u - u = c - (1 / 2 : ℝ) • u := by ext i; simp; ring
      have hsum : (1 / 2 : ℝ) • (c + (1 / 2 : ℝ) • u + (c - (1 / 2 : ℝ) • u)) = c := by
        ext i; simp; ring
      have hdiff : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by ext i; simp; ring
      have h2 : vPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c + (‖u‖ / 2) • σ := by
        funext σ; unfold vPost; rw [hsum, hdiff]
      have h3 : wPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c - (‖u‖ / 2) • σ := by
        funext σ; unfold wPost; rw [hsum, hdiff]
      simp only [h1, h2, h3]
    simp_rw [hstep3]
    -- Step 4: Swap `u` and `c`, then convert `u` to spherical coordinates `(ω, r)`
    have hmeas_uc : Measurable (fun p : V × V => ∫⁻ σ : Direction,
        ENNReal.ofReal ‖p.1‖ *
          G (p.2 + (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)
            (p.2 + (‖p.1‖ / 2) • σ.1) (p.2 - (‖p.1‖ / 2) • σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (V × V) × Direction =>
          ENNReal.ofReal ‖p.1.1‖ *
            G (p.1.2 + (1 / 2 : ℝ) • p.1.1) (p.1.2 - (1 / 2 : ℝ) • p.1.1)
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1) (p.1.2 - (‖p.1.1‖ / 2) • p.2.1)) := by
        have h1 : Measurable (fun p : (V × V) × Direction => ENNReal.ofReal ‖p.1.1‖) := by fun_prop
        have h2 : Measurable (fun p : (V × V) × Direction =>
            ((p.1.2 + (1 / 2 : ℝ) • p.1.1, p.1.2 - (1 / 2 : ℝ) • p.1.1),
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1, p.1.2 - (‖p.1.1‖ / 2) • p.2.1))) := by fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_uc.aemeasurable]
    have hsph : ∀ c : V,
        (∫⁻ u : V, ∫⁻ σ : Direction,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb) =
        (sphereArea Set.univ)⁻¹ *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
            (∫⁻ ω : Direction, ∫⁻ σ : Direction,
              G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
              ∂sphereArea ∂sphereArea) := by
      intro c
      have hzero : (volume : Measure V) ({0} : Set V) = 0 := measure_singleton 0
      let Φ : V → ℝ≥0∞ := fun u =>
        ∫⁻ σ : Direction,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb
      have hcompl : (∫⁻ u : V, Φ u) =
          ∫⁻ u : ({(0 : V)}ᶜ : Set V), Φ u.1
            ∂((volume : Measure V).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton 0).compl Φ]
        rw [← lintegral_add_compl _ (measurableSet_singleton (0 : V))]
        simp [hzero]
      rw [hcompl]
      have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure V)
      have hdim : Module.finrank ℝ V - 1 = 2 := by simp [V]
      rw [hdim] at hmp
      let e := homeomorphUnitSphereProd V
      have heq :
          (∫⁻ u : ({(0 : V)}ᶜ : Set V), Φ u.1
            ∂((volume : Measure V).comap Subtype.val)) =
          ∫⁻ p : Direction × Ioi (0 : ℝ), Φ (p.2.1 • p.1.1)
            ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
        unfold sphereArea
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
        congr 1; ext u
        have hsmul : (e u).2.1 • (e u).1.1 = u.1 := congrArg Subtype.val (e.symm_apply_apply u)
        rw [hsmul]
      rw [heq]
      have hΦ_meas : Measurable Φ := by
        have hm : Measurable (fun p : V × Direction =>
            ENNReal.ofReal ‖p.1‖ *
              G (c + (1 / 2 : ℝ) • p.1) (c - (1 / 2 : ℝ) • p.1)
                (c + (‖p.1‖ / 2) • p.2.1) (c - (‖p.1‖ / 2) • p.2.1)) := by
          have h1 : Measurable (fun p : V × Direction => ENNReal.ofReal ‖p.1‖) := by fun_prop
          have h2 : Measurable (fun p : V × Direction =>
              ((c + (1 / 2 : ℝ) • p.1, c - (1 / 2 : ℝ) • p.1),
                (c + (‖p.1‖ / 2) • p.2.1, c - (‖p.1‖ / 2) • p.2.1))) := by fun_prop
          exact h1.mul (hG.comp h2)
        exact hm.lintegral_prod_right'
      have hcomp_meas : Measurable (fun p : Direction × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) :=
        hΦ_meas.comp (measurable_snd.subtypeVal.smul measurable_fst.subtypeVal)
      rw [lintegral_prod_symm (fun p : Direction × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) hcomp_meas.aemeasurable]
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
      · simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ ω : Direction, Φ (r • ω.1) ∂sphereArea)]
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        have hinner : ∀ ω : Direction,
            Φ (r • ω.1) = (sphereArea Set.univ)⁻¹ * (ENNReal.ofReal r *
              ∫⁻ σ : Direction,
                G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                  (c + (r / 2) • σ.1) (c - (r / 2) • σ.1) ∂sphereArea) := by
          intro ω
          have hω : ‖ω.1‖ = 1 := by simp
          have hnorm : ‖r • ω.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr0), hω, mul_one]
          have hsmul : (1 / 2 : ℝ) • (r • ω.1) = (r / 2) • ω.1 := by
            rw [smul_smul]; congr 1; ring
          dsimp only [Φ]
          unfold sphereProb
          rw [lintegral_smul_measure]
          simp only [hnorm, hsmul, smul_eq_mul]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hr3 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r = ENNReal.ofReal (r ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2)) (sphereArea Set.univ)⁻¹,
          mul_assoc (sphereArea Set.univ)⁻¹, ← mul_assoc (ENNReal.ofReal (r ^ 2)), hr3]
      · fun_prop
      · exact hcomp_meas.lintegral_prod_left'
    simp_rw [hsph]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
  -- Apply `hrewrite` to both `F` and `F_swap`, then swap `ω` and `σ`!
  let Fswap : V → V → V → V → ℝ≥0∞ := fun v w v' w' => F v' w' v w
  have hFswap : Measurable (fun p : (V × V) × (V × V) => Fswap p.1.1 p.1.2 p.2.1 p.2.2) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  rw [hrewrite F hF, hrewrite Fswap hFswap]
  congr 1; congr 1; ext c; congr 1; ext r; congr 1
  have hm : Measurable (fun p : Direction × Direction =>
      F (c + (r / 2) • p.1.1) (c - (r / 2) • p.1.1)
        (c + (r / 2) • p.2.1) (c - (r / 2) • p.2.1)) := by
    have h1 : Measurable (fun p : Direction × Direction =>
        ((c + (r / 2) • p.1.1, c - (r / 2) • p.1.1),
          (c + (r / 2) • p.2.1, c - (r / 2) • p.2.1))) := by fun_prop
    exact hF.comp h1
  exact lintegral_lintegral_swap hm.aemeasurable

theorem vPost_eq (v w : V) (σ : Direction) : vPost v w σ.val = left v w σ := by
  unfold vPost left
  rw [smul_add _ (v + w) _, smul_smul, one_div, div_eq_mul_inv, mul_comm ‖v-w‖]

theorem wPost_eq (v w : V) (σ : Direction) : wPost v w σ.val = right v w σ := by
  unfold wPost right
  rw [smul_sub, smul_smul, one_div, div_eq_mul_inv, mul_comm ‖v-w‖]

end Exchange
end Matter
end

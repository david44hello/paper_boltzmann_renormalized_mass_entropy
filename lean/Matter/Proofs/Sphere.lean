-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.Exchange

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ## Angular integration in three dimensions
Adapted from the sphere geometry for the hard-sphere slab problem. -/
namespace Exchange
open scoped Pointwise BoundedContinuousFunction
/-- Standard basis vector `e_i ∈ ℝ³`. -/
noncomputable def stdBasis (i : Fin 3) : V :=
  EuclideanSpace.single i (1 : ℝ)

/-- Cross product on `V`. -/
noncomputable def cross3 (a b : V) : V :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

/-- First orthonormal basis vector in `ω^⊥` for `ω ∈ 𝕊²`. -/
noncomputable def orthoE1 (ω : V) : V :=
  let ref : V := if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0
  let proj : V := ref - (inner ℝ ref ω) • ω
  (‖proj‖)⁻¹ • proj

/-- Second orthonormal basis vector in `ω^⊥` for `ω ∈ 𝕊²`. -/
noncomputable def orthoE2 (ω : V) : V :=
  cross3 ω (orthoE1 ω)

lemma norm_sq_vec3 (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_vec3 (x y : V) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

lemma stdBasis_apply (i j : Fin 3) :
    stdBasis i j = if j = i then 1 else 0 := by
  unfold stdBasis
  simp [PiLp.single_apply]

lemma stdBasis_norm (i : Fin 3) : ‖stdBasis i‖ = 1 := by
  unfold stdBasis
  simp

lemma inner_stdBasis_left (i : Fin 3) (x : V) :
    inner ℝ (stdBasis i) x = x i := by
  rw [inner_vec3]
  fin_cases i <;> simp [stdBasis_apply]

lemma orthoE1_proj_norm_pos {ω : V} (hω : ‖ω‖ = 1) :
    let ref : V := if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0
    0 < ‖ref - (inner ℝ ref ω) • ω‖ := by
  intro ref
  have href_norm : ‖ref‖ = 1 := by
    dsimp [ref]; split_ifs <;> exact stdBasis_norm _
  have hsq : ‖ref - (inner ℝ ref ω) • ω‖ ^ 2 = 1 - (inner ℝ ref ω) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hω, mul_one,
      sq_abs, href_norm]
    ring
  have habs : (inner ℝ ref ω) ^ 2 ≤ 3 / 4 := by
    dsimp [ref]
    split_ifs with h2
    · rw [inner_stdBasis_left]
      have h2' : |ω 2| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (ω 2)]
      rw [sq_abs] at h2'
      linarith
    · rw [inner_stdBasis_left]
      have h2' : 1 / 2 ≤ |ω 2| := le_of_not_gt h2
      have h2sq : (1 / 4 : ℝ) ≤ ω 2 ^ 2 := by
        have : (1 / 2 : ℝ) ^ 2 ≤ |ω 2| ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
      have hsum := norm_sq_vec3 ω
      rw [hω, one_pow] at hsum
      nlinarith [sq_nonneg (ω 1)]
  have hpos_sq : 0 < ‖ref - (inner ℝ ref ω) • ω‖ ^ 2 := by linarith
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h, zero_pow two_ne_zero] at hpos_sq; linarith)

lemma orthoE1_norm {ω : V} (hω : ‖ω‖ = 1) : ‖orthoE1 ω‖ = 1 := by
  unfold orthoE1
  dsimp only
  have hpos := orthoE1_proj_norm_pos hω
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (ne_of_gt hpos)]

lemma orthoE1_inner_eq_zero {ω : V} (hω : ‖ω‖ = 1) :
    inner ℝ (orthoE1 ω) ω = 0 := by
  unfold orthoE1
  dsimp only
  rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hω]
  simp

lemma cross3_apply_0 (a b : V) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  unfold cross3; simp

lemma cross3_apply_1 (a b : V) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  unfold cross3; simp

lemma cross3_apply_2 (a b : V) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  unfold cross3; simp

lemma cross3_inner_left (a b : V) : inner ℝ (cross3 a b) a = 0 := by
  rw [inner_vec3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma cross3_inner_right (a b : V) : inner ℝ (cross3 a b) b = 0 := by
  rw [inner_vec3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma cross3_norm_sq (a b : V) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3, norm_sq_vec3, inner_vec3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

lemma orthoE2_norm {ω : V} (hω : ‖ω‖ = 1) : ‖orthoE2 ω‖ = 1 := by
  unfold orthoE2
  have h1 : ‖orthoE1 ω‖ = 1 := orthoE1_norm hω
  have horth : inner ℝ ω (orthoE1 ω) = 0 := by
    rw [real_inner_comm]; exact orthoE1_inner_eq_zero hω
  have hsq : ‖cross3 ω (orthoE1 ω)‖ ^ 2 = 1 := by
    rw [cross3_norm_sq, hω, h1, horth]; ring
  nlinarith [norm_nonneg (cross3 ω (orthoE1 ω))]

lemma orthoE2_inner_ω_eq_zero {ω : V} : inner ℝ (orthoE2 ω) ω = 0 :=
  cross3_inner_left ω (orthoE1 ω)

lemma orthoE2_inner_e1_eq_zero {ω : V} : inner ℝ (orthoE2 ω) (orthoE1 ω) = 0 :=
  cross3_inner_right ω (orthoE1 ω)

theorem sphereArea_univ_eq : sphereArea Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  unfold sphereArea
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball]
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  rw [hdim]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hgamma]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hsqrt3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hfrac : Real.sqrt Real.pi ^ 3 / ((3 / 4 : ℝ) * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
    rw [hsqrt3]; field_simp
  rw [hfrac, ENNReal.ofReal_one, one_pow, one_mul,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- `sphereArea` is invariant under every linear isometry `R : V ≃ₗᵢ[ℝ] V`. -/
theorem sphereArea_isometry_invariant (R : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving
      (fun ω : Direction => (⟨R ω.1, by simp [Direction]⟩ : Direction))
      sphereArea sphereArea := by
  let fR : Direction → Direction := fun ω => ⟨R ω.1, by simp [Direction]⟩
  have hfR_meas : Measurable fR :=
    (R.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  refine ⟨hfR_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hfR_meas hs]
  unfold sphereArea
  rw [Measure.toSphere_apply' _ (hfR_meas hs), Measure.toSphere_apply' _ hs]
  congr 1
  have himg : (Subtype.val : Direction → V) '' (fR ⁻¹' s) = R ⁻¹' ((Subtype.val : Direction → V) '' s) := by
    ext x
    simp only [mem_image, mem_preimage, fR, Subtype.exists]
    constructor
    · rintro ⟨y, hy, hmem, rfl⟩
      have hy1 : ‖y‖ = 1 := by simpa [Direction] using hy
      exact ⟨R y, by simp [Direction, hy1], hmem, rfl⟩
    · rintro ⟨z, hz, hmem, hxz⟩
      have hx : x ∈ Metric.sphere (0 : V) 1 := by
        have : ‖x‖ = ‖R x‖ := (R.norm_map x).symm
        rw [← hxz] at this
        simpa [Direction, this] using hz
      refine ⟨x, hx, ?_, rfl⟩
      convert hmem using 1
      exact Subtype.ext hxz.symm
  have hsmul : Ioo (0 : ℝ) 1 • (R ⁻¹' ((Subtype.val : Direction → V) '' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : Direction → V) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_preimage]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨t, ht, R y, hy, by simp [map_smul]⟩
    · rintro ⟨t, ht, z, hz, hxz⟩
      refine ⟨t, ht, R.symm z, by simpa using hz, ?_⟩
      apply R.injective
      simpa [map_smul] using hxz
  rw [himg, hsmul]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-- Auxiliary 1D Gaussian-radial integral `∫₀^∞ r² exp(-r²) dr` is strictly positive and finite. -/
lemma lintegral_r2_exp_neg_r2_pos_and_ne_top :
    (0 : ℝ≥0∞) < (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))) ∧
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))) ≠ ⊤ := by
  constructor
  · have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans zero_lt_one hx.1
    have hlow : ENNReal.ofReal (Real.exp (-4)) ≤
        ∫⁻ r in Ioc (1 : ℝ) 2, ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
      calc ENNReal.ofReal (Real.exp (-4))
          = ENNReal.ofReal (Real.exp (-4)) * volume (Ioc (1 : ℝ) 2) := by
            rw [Real.volume_Ioc]; norm_num
        _ = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in Ioc (1 : ℝ) 2, ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_
            have hr1 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
            have hr4 : -4 ≤ -r ^ 2 := by nlinarith [hr.1, hr.2]
            calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
              _ ≤ r ^ 2 * Real.exp (-r ^ 2) := mul_le_mul hr1 (Real.exp_le_exp.mpr hr4)
                  (by positivity) (by positivity)
    exact lt_of_lt_of_le (by simp [Real.exp_pos]) (le_trans hlow (lintegral_mono_set hsub))
  · have hle : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (1 / 2) * (r * Real.exp (-r ^ 2 / 2))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr => ENNReal.ofReal_le_ofReal ?_
      have hr0 : 0 < r := hr
      have hexp : r ≤ Real.exp (1 / 2 + r ^ 2 / 2) := by
        have h1 := Real.add_one_le_exp (r ^ 2 / 2 - 1 / 2)
        have h2 : r ≤ r ^ 2 / 2 + 1 / 2 := by nlinarith [sq_nonneg (r - 1)]
        calc r ≤ r ^ 2 / 2 + 1 / 2 := h2
          _ ≤ Real.exp (r ^ 2 / 2 - 1 / 2) := by linarith
          _ ≤ Real.exp (1 / 2 + r ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hr0)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-r ^ 2)).le
      calc r ^ 2 * Real.exp (-r ^ 2)
          = (r * r) * Real.exp (-r ^ 2) := by ring
        _ ≤ (r * Real.exp (1 / 2 + r ^ 2 / 2)) * Real.exp (-r ^ 2) := hmul2
        _ = Real.exp (1 / 2) * (r * Real.exp (-r ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add]
            ring_nf
    refine ne_top_of_le_ne_top ?_ hle
    -- `∫₀^∞ r exp(-r²/2) dr = 1`
    let F : ℝ → ℝ := fun r => -Real.exp (-r ^ 2 / 2)
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * Real.exp (-r ^ 2 / 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-r) r := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        convert (hp.neg).div_const 2 using 1; ring
      convert h1.exp.neg using 1; ring
    have htend : Tendsto F atTop (nhds 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
      have hexp : Tendsto (fun r : ℝ => Real.exp (-(r ^ 2 / 2))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      have hF : F = fun r => -Real.exp (-(r ^ 2 / 2)) := by ext r; simp [F, neg_div]
      rw [hF]; simpa using hexp.neg
    have hint : IntegrableOn (fun r : ℝ => Real.exp (1 / 2) * (r * Real.exp (-r ^ 2 / 2)))
        (Ioi 0) volume :=
      (integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
        (fun r hr => hderiv r (le_of_lt hr))
        (fun r hr => by have := mem_Ioi.mp hr; positivity) htend).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have : 0 < r := hr; positivity)]
    exact ENNReal.ofReal_ne_top

/-- Coordinate-2 marginal of `sphereArea`:
`∫⁻ ω ∈ 𝕊², G (ω 2) dω = 2π ∫⁻ u ∈ (-1, 1), G u du`. -/
lemma sphereArea_coord2 (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω : Direction, G (ω.1 2) ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioo (-1 : ℝ) 1, G u := by
  set C : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))
  obtain ⟨hCpos, hCtop⟩ := lintegral_r2_exp_neg_r2_pos_and_ne_top
  have hC0 : C ≠ 0 := ne_of_gt hCpos
  -- Evaluate `I = ∫⁻ x : V, exp(-‖x‖²) * G (x 2 / ‖x‖)` in spherical & cylindrical coords
  let I : ℝ≥0∞ := ∫⁻ x : V, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖)
  -- Way A: spherical coordinates (`measurePreserving_homeomorphUnitSphereProd`)
  have hWayA : I = (∫⁻ ω : Direction, G (ω.1 2) ∂sphereArea) * C := by
    dsimp only [I]
    have hzero : (volume : Measure V) ({0} : Set V) = 0 := measure_singleton 0
    have hcompl : (∫⁻ x : V, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖)) =
        ∫⁻ x : ({(0 : V)}ᶜ : Set V),
          ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) * G (x.1 2 / ‖x.1‖)
          ∂((volume : Measure V).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton 0).compl
        (fun x : V => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖))]
      rw [← lintegral_add_compl _ (measurableSet_singleton (0 : V))]
      simp [hzero]
    rw [hcompl]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure V)
    have hdim : Module.finrank ℝ V - 1 = 2 := by simp [V]
    rw [hdim] at hmp
    let e := homeomorphUnitSphereProd V
    have heq :
        (∫⁻ x : ({(0 : V)}ᶜ : Set V),
          ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) * G (x.1 2 / ‖x.1‖)
          ∂((volume : Measure V).comap Subtype.val)) =
        ∫⁻ p : Direction × Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-p.2.1 ^ 2)) * G (p.1.1 2)
          ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
      unfold sphereArea
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      congr 1; ext x
      have hnorm : (e x).2.1 = ‖x.1‖ := by simp [e]
      have hsmul : (e x).2.1 • (e x).1.1 = x.1 := congrArg Subtype.val (e.symm_apply_apply x)
      have hx_ne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      have hcoord : x.1 2 / ‖x.1‖ = (e x).1.1 2 := by
        have h2 : (e x).2.1 * (e x).1.1 2 = x.1 2 := by
          have := congrArg (fun v : V => v 2) hsmul
          simpa using this
        rw [← h2, hnorm, mul_div_cancel_left₀ _ hx_ne]
      rw [hnorm, hcoord]
    rw [heq, lintegral_prod]
    · simp_rw [Measure.volumeIoiPow]
      have hinner : ∀ ω : Direction,
          (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r.1 ^ 2)) * G (ω.1 2)
            ∂(Measure.comap Subtype.val volume).withDensity (fun r => ENNReal.ofReal (r.1 ^ 2))) =
          G (ω.1 2) * C := by
        intro ω
        rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * G (ω.1 2)))]
        have hrew : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * G (ω.1 2)) =
            G (ω.1 2) * ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
          intro r _
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
          lintegral_const_mul _ (by fun_prop : Measurable fun r : ℝ =>
            ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)))]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ hCtop]
    · exact ((by fun_prop : Measurable fun p : Direction × Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-p.2.1 ^ 2))).mul
        (hG.comp (by fun_prop : Measurable fun p : Direction × Ioi (0 : ℝ) => p.1.1 2))).aemeasurable
  -- Way B: cylindrical coordinates `(x 0, x 1, x 2) = (ρ cos θ, ρ sin θ, z)`
  have hWayB : I = (ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioo (-1 : ℝ) 1, G u) * C := by
    dsimp only [I]
    let eFin : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))).trans
        (MeasurableEquiv.prodComm)
    have heFin_mp : MeasurePreserving eFin volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
      have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
        volume_preserving_finTwoArrow ℝ
      have h3 : MeasurePreserving
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod h2
      have h4 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ × ℝ))
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      have h1' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
          volume (volume.prod volume) := by
        simpa only [Measure.volume_eq_prod] using h1
      have hcomp := h4.comp (h3.comp h1')
      simpa only [eFin, MeasurableEquiv.coe_trans, Measure.volume_eq_prod] using hcomp
    let e3 : V ≃ᵐ (ℝ × ℝ) × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans eFin
    have he3_mp : MeasurePreserving e3 volume volume :=
      heFin_mp.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    have he3_apply : ∀ x : V, e3 x = ((x 0, x 1), x 2) := fun _ => rfl
    have hcyl1 : (∫⁻ x : V, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖)) =
        ∫⁻ p : (ℝ × ℝ) × ℝ,
          ENNReal.ofReal (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2))) *
            G (p.2 / Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)) := by
      rw [← he3_mp.lintegral_comp_emb e3.measurableEmbedding]
      congr 1; ext x
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_vec3 x
      have hnorm : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
      rw [he3_apply, hsq, hnorm]
    rw [hcyl1, Measure.volume_eq_prod, lintegral_prod]
    · rw [lintegral_lintegral_swap]
      · have hpolar : ∀ z : ℝ,
            (∫⁻ q : ℝ × ℝ,
              ENNReal.ofReal (Real.exp (-(q.1 ^ 2 + q.2 ^ 2 + z ^ 2))) *
                G (z / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + z ^ 2))) =
            ENNReal.ofReal (2 * Real.pi) *
              ∫⁻ ρ in Ioi (0 : ℝ),
                ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
                  G (z / Real.sqrt (ρ ^ 2 + z ^ 2)) := by
          intro z
          rw [← lintegral_comp_polarCoord_symm]
          rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
            Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
          · have hinner : ∀ ρ : ℝ,
                (∫⁻ θ in Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal ρ •
                    (ENNReal.ofReal (Real.exp (-((polarCoord.symm (ρ, θ)).1 ^ 2 +
                      (polarCoord.symm (ρ, θ)).2 ^ 2 + z ^ 2))) *
                    G (z / Real.sqrt ((polarCoord.symm (ρ, θ)).1 ^ 2 +
                      (polarCoord.symm (ρ, θ)).2 ^ 2 + z ^ 2)))) =
                ENNReal.ofReal (2 * Real.pi) *
                  (ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
                    G (z / Real.sqrt (ρ ^ 2 + z ^ 2))) := by
              intro ρ
              have hrad : ∀ θ : ℝ,
                  (polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2 = ρ ^ 2 := by
                intro θ; simp only [polarCoord_symm_apply]
                have hcs := Real.cos_sq_add_sin_sq θ; nlinarith
              simp_rw [hrad, smul_eq_mul, setLIntegral_const, Real.volume_Ioo,
                show Real.pi - -Real.pi = 2 * Real.pi by ring]
              by_cases hρ : 0 ≤ ρ
              · rw [← mul_assoc, ← ENNReal.ofReal_mul hρ, mul_comm]
              · have hρ0 : ENNReal.ofReal ρ = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hρ)
                have hρ1 : ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) = 0 :=
                  ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hρ) (by positivity))
                rw [hρ0, hρ1]; simp
            simp_rw [hinner]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
              ((by fun_prop : Measurable fun p : ℝ × ℝ =>
                ENNReal.ofReal (Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2)))).mul
                (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
                  z / Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2))))).aemeasurable
        simp_rw [hpolar]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        · have hsub_z : ∀ ρ ∈ Ioi (0 : ℝ),
              (∫⁻ z : ℝ, ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
                G (z / Real.sqrt (ρ ^ 2 + z ^ 2))) =
              ∫⁻ t in Ioo (-1 : ℝ) 1,
                ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * G t := by
            intro ρ hρ
            have hρpos : 0 < ρ := hρ
            let φ : ℝ → ℝ := fun t => ρ * t / Real.sqrt (1 - t ^ 2)
            have himg : φ '' Ioo (-1 : ℝ) 1 = Set.univ := by
              ext z; simp only [mem_image, mem_Ioo, mem_univ, iff_true]
              set t := z / Real.sqrt (ρ ^ 2 + z ^ 2)
              have hden : 0 < Real.sqrt (ρ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
              have h1mt2 : 1 - t ^ 2 = ρ ^ 2 / (ρ ^ 2 + z ^ 2) := by
                dsimp [t]; rw [div_pow, Real.sq_sqrt (by positivity)]
                have hne : ρ ^ 2 + z ^ 2 ≠ 0 := by positivity
                field_simp; ring
              have ht1 : -1 < t ∧ t < 1 := by
                have ht2 : t ^ 2 < 1 := by
                  have hpos : 0 < ρ ^ 2 / (ρ ^ 2 + z ^ 2) := by positivity
                  linarith [h1mt2]
                exact abs_lt.mp (by nlinarith [sq_abs t, abs_nonneg t])
              refine ⟨t, ht1, ?_⟩
              dsimp [φ]
              rw [h1mt2, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hρpos)]
              dsimp [t]
              have hne : Real.sqrt (ρ ^ 2 + z ^ 2) ≠ 0 := ne_of_gt hden
              field_simp
            have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
                HasDerivWithinAt φ (ρ * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) (Ioo (-1) 1) t := by
              intro t ht
              have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
              have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt2)
              have hd_num : HasDerivAt (fun s : ℝ => ρ * s) ρ t := by
                simpa using (hasDerivAt_id t).const_mul ρ
              have hd_in : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
                have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
                convert hp.const_sub (1 : ℝ) using 1; ring
              have hd_den : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
                  (-t / Real.sqrt (1 - t ^ 2)) t := by
                have hpow_d := hd_in.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt h1mt2))
                have heq_f : (fun s : ℝ => Real.sqrt (1 - s ^ 2)) = fun s => (1 - s ^ 2) ^ (1 / 2 : ℝ) := by
                  ext s; exact Real.sqrt_eq_rpow _
                rw [heq_f]
                convert hpow_d using 1
                rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
                  Real.rpow_neg (le_of_lt h1mt2), ← Real.sqrt_eq_rpow]
                field_simp
              have hq := hd_num.div hd_den hsqrt_ne
              have hpow : (1 - t ^ 2) ^ (-(3 : ℝ) / 2) =
                  (Real.sqrt (1 - t ^ 2) * (1 - t ^ 2))⁻¹ := by
                rw [show (-(3 : ℝ) / 2) = -(1 / 2 + 1) by norm_num,
                  Real.rpow_neg (le_of_lt h1mt2), Real.rpow_add h1mt2,
                  ← Real.sqrt_eq_rpow, Real.rpow_one]
              convert hq.hasDerivWithinAt using 1
              rw [hpow, Real.sq_sqrt (le_of_lt h1mt2)]
              have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
              field_simp
              rw [Real.sq_sqrt (le_of_lt h1mt2)]; ring
            have hinj : InjOn φ (Ioo (-1) 1) := by
              intro t1 ht1 t2 ht2 heq
              have hmono : StrictMonoOn φ (Ioo (-1) 1) :=
                strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
                  (fun t ht => (hderiv t ht).continuousWithinAt)
                  (fun t ht => by
                    rw [interior_Ioo] at ht
                    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
                    have hd := (hderiv t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
                    rw [hd.deriv]; positivity)
              exact hmono.injOn ht1 ht2 heq
            rw [← setLIntegral_univ, ← himg,
              lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
            refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
            have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
            have hsq : ρ ^ 2 + (φ t) ^ 2 = ρ ^ 2 / (1 - t ^ 2) := by
              dsimp [φ]; rw [div_pow, Real.sq_sqrt (le_of_lt h1mt2)]
              have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
              field_simp; ring
            have hrat : φ t / Real.sqrt (ρ ^ 2 + (φ t) ^ 2) = t := by
              rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hρpos)]
              dsimp [φ]
              have hne1 : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt2)
              field_simp
            rw [hrat, hsq, abs_of_pos (by positivity), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
          rw [setLIntegral_congr_fun measurableSet_Ioi hsub_z, lintegral_lintegral_swap]
          · have hsub_r : ∀ t ∈ Ioo (-1 : ℝ) 1,
                (∫⁻ ρ in Ioi (0 : ℝ),
                  ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                    Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * G t) =
                G t * C := by
              intro t ht
              have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
              set c := Real.sqrt (1 - t ^ 2)
              have hc : 0 < c := Real.sqrt_pos.mpr h1mt2
              have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt2)
              have himg : (fun r : ℝ => c * r) '' Ioi (0 : ℝ) = Ioi 0 := by
                ext ρ; simp only [mem_image, mem_Ioi]
                constructor
                · rintro ⟨r, hr, rfl⟩; positivity
                · intro hρ; exact ⟨ρ / c, by positivity, mul_div_cancel₀ ρ (ne_of_gt hc)⟩
              have hderiv : ∀ r ∈ Ioi (0 : ℝ),
                  HasDerivWithinAt (fun r : ℝ => c * r) c (Ioi 0) r := fun r _ => by
                simpa using ((hasDerivAt_id' r).const_mul c).hasDerivWithinAt
              have hinj : InjOn (fun r : ℝ => c * r) (Ioi 0) :=
                (mul_right_injective₀ (ne_of_gt hc)).injOn
              rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
              have hsimp : ∀ r ∈ Ioi (0 : ℝ),
                  ENNReal.ofReal |c| *
                    (ENNReal.ofReal ((c * r) ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                      Real.exp (-((c * r) ^ 2 / (1 - t ^ 2)))) * G t) =
                  G t * ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
                intro r _
                rw [abs_of_pos hc, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc), mul_comm _ (G t)]
                congr 2
                have hpow : c * (c ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) = 1 := by
                  rw [hc2, show (-(3 : ℝ) / 2) = -(1 / 2 + 1) by norm_num,
                    Real.rpow_neg (le_of_lt h1mt2), Real.rpow_add h1mt2,
                    ← Real.sqrt_eq_rpow, Real.rpow_one]
                  change c * ((1 - t ^ 2) * (c * (1 - t ^ 2))⁻¹) = 1
                  have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
                  have hcn : c ≠ 0 := ne_of_gt hc
                  field_simp
                have hexp : (c * r) ^ 2 / (1 - t ^ 2) = r ^ 2 := by
                  rw [mul_pow, hc2, mul_div_cancel_left₀ _ (ne_of_gt h1mt2)]
                rw [hexp, mul_pow]
                calc c * (c ^ 2 * r ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2))
                    = (c * (c ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2))) * (r ^ 2 * Real.exp (-r ^ 2)) := by ring
                  _ = r ^ 2 * Real.exp (-r ^ 2) := by rw [hpow, one_mul]
              rw [setLIntegral_congr_fun measurableSet_Ioi hsimp,
                lintegral_const_mul _ (by fun_prop)]
            rw [setLIntegral_congr_fun measurableSet_Ioo hsub_r,
              lintegral_mul_const _ hG, mul_assoc]
          · exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
              ENNReal.ofReal (p.1 ^ 2 * (1 - p.2 ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-(p.1 ^ 2 / (1 - p.2 ^ 2))))).mul
              (hG.comp measurable_snd)).aemeasurable
        · exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.2 * Real.exp (-(p.2 ^ 2 + p.1 ^ 2)))).mul
            (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
              p.1 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)))).aemeasurable
      · exact ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).mul
          (hG.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
            p.2 / Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).aemeasurable
    · exact ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).mul
        (hG.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
          p.2 / Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).aemeasurable
  exact (ENNReal.mul_left_inj hC0 hCtop).mp (hWayA.symm.trans hWayB)

/-- Archimedes' hat-box theorem on `𝕊²`: for `v ≠ 0`, `ω ↦ ⟨v, ω⟩` pushes `sphereArea` forward
to `(2π / ‖v‖)` times Lebesgue measure on `(-‖v‖, ‖v‖)`. -/
theorem sphere_dot_uniform (v : V) (hv : v ≠ 0) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω : Direction, F (inner ℝ v ω.1) ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi / ‖v‖) * ∫⁻ β in Ioo (-‖v‖) ‖v‖, F β := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set ω0 : V := (‖v‖)⁻¹ • v
  have hω0 : ‖ω0‖ = 1 := by
    simp [ω0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (ne_of_gt hvpos)]
  set e1 : V := orthoE1 ω0
  set e2 : V := orthoE2 ω0
  have he1 : ‖e1‖ = 1 := orthoE1_norm hω0
  have he2 : ‖e2‖ = 1 := orthoE2_norm hω0
  have h10 : inner ℝ e1 ω0 = 0 := orthoE1_inner_eq_zero hω0
  have h20 : inner ℝ e2 ω0 = 0 := orthoE2_inner_ω_eq_zero
  have h21 : inner ℝ e2 e1 = 0 := orthoE2_inner_e1_eq_zero
  have h01 : inner ℝ ω0 e1 = 0 := by rw [real_inner_comm]; exact h10
  have h02 : inner ℝ ω0 e2 = 0 := by rw [real_inner_comm]; exact h20
  have h12 : inner ℝ e1 e2 = 0 := by rw [real_inner_comm]; exact h21
  let vecs : Fin 3 → V := ![e1, e2, ω0]
  have horth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vecs, hω0, he1, he2, h10, h20, h21, h01, h02, h12]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ V := by simp [V]
  let b : OrthonormalBasis (Fin 3) ℝ V :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hspan : Submodule.span ℝ (Set.range vecs) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, hcard])
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  let R : V ≃ₗᵢ[ℝ] V := b.repr.symm
  have hR_inner : ∀ ω : Direction, inner ℝ v (R ω.1) = ‖v‖ * ω.1 2 := by
    intro ω
    have hv_eq : v = ‖v‖ • b 2 := by
      have hb2 : b 2 = ω0 := by simp [b, vecs]
      rw [hb2]; simp [ω0, smul_smul, mul_inv_cancel₀ (ne_of_gt hvpos)]
    conv_lhs => rw [hv_eq]
    rw [inner_smul_left]
    simp only [R, conj_trivial]
    have hrepr : inner ℝ (b 2) (b.repr.symm ω.1) = (b.repr (b.repr.symm ω.1)) 2 :=
      (b.repr_apply_apply (b.repr.symm ω.1) 2).symm
    rw [hrepr, LinearIsometryEquiv.apply_symm_apply]
  let fR : Direction → Direction := fun ω => ⟨R ω.1, by simp [Direction]⟩
  have hmp := sphereArea_isometry_invariant R
  have hrot : (∫⁻ ω : Direction, F (inner ℝ v ω.1) ∂sphereArea) =
      ∫⁻ ω : Direction, F (‖v‖ * ω.1 2) ∂sphereArea := by
    have hemb : MeasurableEmbedding fR :=
      (Homeomorph.mk
        ⟨fR, fun ω => ⟨R.symm ω.1, by simp [Direction]⟩,
          fun ω => by ext; simp [fR], fun ω => by ext; simp [fR]⟩
        ((R.continuous.comp continuous_subtypeVal).subtype_mk (fun ω => by simp [Direction]))
        ((R.symm.continuous.comp continuous_subtypeVal).subtype_mk (fun ω => by simp [Direction]))).measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb]
    congr 1; ext ω; simp only [hR_inner]
  rw [hrot, sphereArea_coord2 (fun u => F (‖v‖ * u)) (hF.comp (measurable_const.mul measurable_id))]
  have himg : (fun u : ℝ => ‖v‖ * u) '' Ioo (-1 : ℝ) 1 = Ioo (-‖v‖) ‖v‖ := by
    ext β; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; constructor <;> nlinarith
    · intro ⟨h1, h2⟩
      refine ⟨β / ‖v‖, ⟨?_, ?_⟩, mul_div_cancel₀ β (ne_of_gt hvpos)⟩
      · rw [lt_div_iff₀ hvpos]; linarith
      · rw [div_lt_iff₀ hvpos]; linarith
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => ‖v‖ * u) ‖v‖ (Ioo (-1) 1) u := fun u _ => by
    simpa using ((hasDerivAt_id' u).const_mul ‖v‖).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => ‖v‖ * u) (Ioo (-1) 1) :=
    (mul_right_injective₀ (ne_of_gt hvpos)).injOn
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj F
  rw [himg] at hsub
  rw [hsub]
  simp_rw [abs_of_pos hvpos]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

end Exchange
end Matter
end

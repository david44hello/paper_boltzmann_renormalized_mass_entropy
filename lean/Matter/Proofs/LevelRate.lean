-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.LevelIntegrate
public import Matter.Proofs.LevelComparison

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

def seriesFactor (k : ℕ) : ℝ :=
  (2:ℝ)^((21:ℝ)/40 * ((k:ℝ)+1)) / (1 - (2:ℝ)^(-(1:ℝ)/40))

private theorem levels_bound {D c a b A T : ℝ} {W L : ℤ → ℝ≥0∞} {k : ℕ}
    (hd : 0 ≤ D) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (ht : 0 ≤ T)
    (h : ∀ J, W J ≤ ENNReal.ofReal (A * (2:ℝ)^J) ∧
      L J ≤ ENNReal.ofReal (a * (1 + T + D) + b * Real.sqrt ((W J).toReal * D)))
    (hw : ∀ J, W J ≤ ENNReal.ofReal c * ENNReal.ofReal D +
      ENNReal.ofReal c * ENNReal.ofReal c * upperTail k L J) (J : ℤ) :
    L J ≤ ENNReal.ofReal (2 * a * (1 + T + D) +
      (2*b*Real.sqrt c + b^2*(c*c)*seriesFactor k) * D) := by
  let S := fun i : ℤ => (L (i+k)).toReal
  have hLf (i : ℤ) : L i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i).2
  have hWf (i : ℤ) : W i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i).1
  have hbound := dyadic_level_bound (k₁ := k) (show 0 ≤ a * (1+T+D) by positivity)
    hb hd hA zero_le_one hc.le (mul_nonneg hc.le hc.le)
    S (fun i => (W i).toReal) (fun i => (L i).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
  have hb₁ (i : ℤ) : (W i).toReal ≤ A * (2:ℝ)^i := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ A * (2:ℝ)^i by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (h i).1
  have hb₂ (i : ℤ) : (L i).toReal ≤ a * (1+T+D) + b * Real.sqrt ((W i).toReal * D) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h i).2).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have ht' (i : ℤ) (hs : Summable (fun l : ℕ => decay l * S (i+l+1))) :
      (W i).toReal ≤ c * D + c*c * ∑' l : ℕ, decay l * S (i+l+1) := by
    have he : upperTail k L i = ENNReal.ofReal (∑' l : ℕ, decay l * S (i+l+1)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (by unfold decay; positivity)
        ENNReal.toReal_nonneg) hs]
      apply tsum_congr
      intro l
      rw [ENNReal.ofReal_mul (by unfold decay; positivity)]
      simp only [S, ENNReal.ofReal_toReal (hLf _)]
    have h₁ := hw i
    rw [he, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (mul_nonneg hc.le hc.le), ← ENNReal.ofReal_add
        (mul_nonneg hc.le hd) (mul_nonneg (mul_nonneg hc.le hc.le)
        (tsum_nonneg (fun _ => mul_nonneg (by unfold decay; positivity) ENNReal.toReal_nonneg)))] at h₁
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hc.le hd)
        (mul_nonneg (mul_nonneg hc.le hc.le) (tsum_nonneg fun _ =>
          mul_nonneg (by unfold decay; positivity) ENNReal.toReal_nonneg))))
  have hb' := hbound hb₁ hb₂ (by intro i; simp [S]) ht' (J-k)
  simp only [S, sub_add_cancel, one_mul, mul_one] at hb'
  rw [← ENNReal.ofReal_toReal (hLf J)]
  apply ENNReal.ofReal_le_ofReal
  exact hb'.trans_eq (by unfold seriesFactor; ring)

theorem crossing_of_levels (point : PointLevels) (transport : TransportLevels) : LocalCrossing := by
  obtain ⟨c,k,hc,hl⟩ := from_point_levels point
  intro M E hM hE
  obtain ⟨a,b,ha,hb,htr⟩ := transport M E hM hE
  let P := 2*b*Real.sqrt c + b^2*(c*c)*seriesFactor k
  let K := 2*a + |P|
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨c + c*c*K, by positivity, ?_⟩
  intro F T ht sol hm he hd he'
  obtain ⟨A,hA,h⟩ := htr F T ht sol hm he hd
  obtain ⟨hu,hw⟩ := hl F T sol ⟨E,he⟩ he'
  let D := (totalD circle hard F 0 T).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hd' : ENNReal.ofReal D = totalD circle hard F 0 T := ENNReal.ofReal_toReal hd
  have small (i : ℕ) : levels F T lowerCount i ≤ ENNReal.ofReal (K * (1+T+D)) := by
    refine (levels_bound (D := D) (k := k) hD hc ha hb hA ht h
      (by rw [hd']; exact hw) i).trans (ENNReal.ofReal_le_ofReal ?_)
    change 2*a*(1+T+D) + P*D ≤ _
    unfold K
    rw [add_mul (2*a) |P|]
    exact add_le_add le_rfl (mul_le_mul (le_abs_self P) (show D ≤ 1+T+D by linarith) hD (abs_nonneg _))
  refine hu.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (iSup_le small) zero_le)).trans ?_)
  rw [← hd', ENNReal.ofReal_add hc.le (by positivity), ENNReal.ofReal_mul
    (show 0 ≤ c*c by positivity), ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_mul hK, ENNReal.ofReal_add (by positivity) hD,
    ENNReal.ofReal_add (by norm_num) ht, ENNReal.ofReal_one, add_mul, mul_assoc]
  simp only [mul_assoc]
  gcongr
  exact le_add_self

end Matter
end

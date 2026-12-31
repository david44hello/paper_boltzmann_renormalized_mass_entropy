-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.OscRotate
public import Matter.Proofs.KernelBorel
public import Matter.Proofs.KernelAbsolute

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Growth

/-- Assign the entire mixed pair to its moving member, and charge
each loss to its own member in a pair of moving particles. -/
def charge (φ : Gas) (B : ℝ) (w v : V) : ℝ :=
  if v = 0 then kernelTest osc φ w 0 else -min B (freq (v-w)*φ w)

theorem charge_meas {φ : Gas} (hφ : RadialTest φ) (B : ℝ) :
    Measurable (Function.uncurry (charge φ B)) := by
  have hk := kernel_measurable oscillating_hyp hφ
  have hm : Measurable (fun p : V × V => freq (p.2-p.1)) :=
    freq_meas.comp (measurable_snd.sub measurable_fst)
  apply Measurable.ite ((measurableSet_singleton (0 : V)).preimage measurable_snd)
  · exact hk.comp (measurable_fst.prodMk measurable_const)
  · exact (measurable_const.min (hm.mul
      (hφ.2.1.continuous.measurable.comp measurable_fst))).neg

variable {φ : Gas} {B : ℝ}

theorem charge_bound (hφ : ∀ v, 0 ≤ φ v)
    (hb : ∀ v w, |kernelTest osc φ v w| ≤ B) (w v : V) :
    |charge φ B w v| ≤ B := by
  unfold charge
  split
  · apply hb
  · rw [abs_neg, abs_of_nonneg (le_min ((abs_nonneg _).trans (hb v w))
      (mul_nonneg (freq_nn _) (hφ w)))]
    exact min_le_left ..

theorem kernel_swap (v w : V) : kernelTest osc φ v w = kernelTest osc φ w v := by
  by_cases he : v = w
  · rw [he]
  simp only [kernelTest, ite_eq_right he, ite_eq_right (Ne.symm he), left, right, norm_sub_rev w v,
    add_comm w v, sub_right_comm]

theorem charge_pair (hφ : ∀ v, 0 ≤ φ v) (hz : φ 0 = 0)
    (hb : ∀ v w, |kernelTest osc φ v w| ≤ B) (w v : V) :
    charge φ B w v + charge φ B v w ≤ kernelTest osc φ w v := by
  have hB := (abs_nonneg _).trans (hb w v)
  have h0 (w) : charge φ B 0 w = 0 := by
    by_cases hw : w = 0
    · simp [hw,charge,kernelTest]
    simp [charge,hw,hz,min_eq_right hB]
  by_cases hv : v = 0
  · rw [hv,h0,add_zero]; simp [charge]
  by_cases hw : w = 0
  · rw [hw,h0,zero_add,kernel_swap]; simp [charge]
  unfold charge
  rw [ite_eq_right hv, ite_eq_right hw]
  have ht := (abs_le.mp (hb w v)).1
  have hp := mul_nonneg (freq_nn (v-w)) (hφ w)
  have hq := mul_nonneg (freq_nn (w-v)) (hφ v)
  by_cases h1 : B ≤ freq (v-w)*φ w
  · rw [min_eq_left h1]
    exact (add_le_of_nonpos_right (neg_nonpos.mpr (le_min hB hq))).trans ht
  by_cases h2 : B ≤ freq (w-v)*φ v
  · rw [min_eq_left h2]
    exact (add_le_of_nonpos_left (neg_nonpos.mpr (le_min hB hp))).trans ht
  rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
  by_cases he : w = v
  · simp [he, freq, kernelTest]
  rw [kernelTest, ite_eq_right he, freq_pos (sub_ne_zero.mpr (Ne.symm he)),
    freq_pos (sub_ne_zero.mpr he), norm_sub_rev v w]
  have hg : 0 ≤ ∫ σ, φ (left w v σ) + φ (right w v σ) ∂angular :=
    integral_nonneg fun _ => add_nonneg (hφ _) (hφ _)
  linarith only [mul_nonneg (oscillating_hyp.positive _ (norm_pos_iff.mpr
    (sub_ne_zero.mpr he))).le hg]

theorem charge_balance {μ : Measure V} [IsFiniteMeasure μ]
    (hreg : RadialTest φ) (hφ : ∀ v, 0 ≤ φ v) (hz : φ 0 = 0)
    (hb : ∀ v w, |kernelTest osc φ v w| ≤ B) :
    (∫ w, ∫ v, charge φ B w v ∂μ ∂μ) ≤ (1/2:ℝ) * weakRate osc φ μ := by
  let F := charge φ B
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_const B).mono' (charge_meas hreg B).aestronglyMeasurable
    exact ae_of_all _ fun p => charge_bound hφ hb p.1 p.2
  have hk : Integrable (Function.uncurry (kernelTest osc φ)) (μ.prod μ) := by
    apply (integrable_const B).mono'
      (kernel_measurable oscillating_hyp hreg).aestronglyMeasurable
    exact ae_of_all _ fun p => hb p.1 p.2
  have ht : (∫ p, Function.uncurry F p + Function.uncurry F p.swap ∂μ.prod μ) ≤
      ∫ p, Function.uncurry (kernelTest osc φ) p ∂μ.prod μ :=
    integral_mono (hi.add hi.swap) hk fun p => charge_pair hφ hz hb p.1 p.2
  have hi' : Integrable (fun p : V × V => Function.uncurry F p.swap) (μ.prod μ) := hi.swap
  rw [integral_add hi hi', integral_prod_swap, integral_prod _ hi, integral_prod _ hk] at ht
  change (∫ w, ∫ v, F w v ∂μ ∂μ) ≤ (1/2:ℝ) * weakRate osc φ μ
  unfold weakRate
  simp only [Function.uncurry_apply_pair] at ht
  linarith only [ht]

end Growth

end Matter
end

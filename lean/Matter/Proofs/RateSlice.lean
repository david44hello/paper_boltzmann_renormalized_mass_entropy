-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.PairRate
public import Matter.Proofs.Clip
public import Matter.Proofs.Exchange
public import Matter.Proofs.GeneralExchange
public import Matter.Proofs.PositivePost

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

theorem observe_rate (g : Gas) (B : Kernel) (gain : Bool)
    (β : ℝ → ℝ≥0∞) (hβ : ∀ r, β r ≠ ⊤) (hg : ∀ᵐ v, 0 ≤ g v) :
    observe B g (fun p => ENNReal.ofReal (productAt gain p) * β p.1.1) =
    ∫⁻ v, collision B g gain v * β (g v) := by
  unfold observe collision
  apply lintegral_congr_ae
  filter_upwards [post_nonnegative g hg] with v hv
  rw [← lintegral_mul_const']
  · apply lintegral_congr_ae
    filter_upwards [hv] with w hw
    rw [← lintegral_mul_const']
    · apply lintegral_congr_ae
      filter_upwards [hw] with σ hσ
      have hp : 0 ≤ productAt gain (valuesAt g v w σ) := by
        cases gain
        · exact hσ.1
        · exact hσ.2
      change ENNReal.ofReal (B v w σ) *
          (ENNReal.ofReal (productAt gain (valuesAt g v w σ)) * β (g v)) =
        ENNReal.ofReal (B v w σ * productAt gain (valuesAt g v w σ)) * β (g v)
      rw [ENNReal.ofReal_mul' hp, mul_assoc]
    · exact hβ (g v)
  · exact hβ (g v)

end Matter
end

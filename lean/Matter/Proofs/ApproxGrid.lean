-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Matter.Proofs.ApproxRate
public import Matter.Proofs.ApproxConserve

@[expose] public section
noncomputable section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Approx

def mesh (g : Gas) (J : ℝ → ℝ) (n : ℕ) : ℝ := scale n / (1 + |mass g + J n|)
def index (h t : ℝ) := ⌊t/h⌋₊
def stamp (h t : ℝ) := (index h t : ℝ) * h

theorem mesh_pos (g : Gas) (J : ℝ → ℝ) (n : ℕ) : 0 < mesh g J n :=
  div_pos (scale_pos n) (by positivity)

theorem mesh_tends (g : Gas) (J : ℝ → ℝ) : Tendsto (mesh g J) atTop (𝓝 0) :=
  squeeze_zero (fun n => (mesh_pos _ _ n).le)
    (fun n => div_le_self (scale_pos _).le (le_add_of_nonneg_right (abs_nonneg _))) scale_zero

theorem stamp_bounds {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    0 ≤ stamp h t ∧ stamp h t ≤ t ∧ t < stamp h t + h := by
  unfold stamp index
  refine ⟨by positivity,(le_div_iff₀ hh).mp (Nat.floor_le (by positivity)),?_⟩
  rw [show (⌊t/h⌋₊:ℝ)*h + h = ((⌊t/h⌋₊:ℝ)+1)*h by ring]
  exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)

theorem index_cell {h t : ℝ} (hh : 0 < h) {i : ℕ}
    (ht : t ∈ Ico ((i:ℝ)*h) (((i:ℝ)+1)*h)) : index h t = i := by
  have hp := (le_div_iff₀ hh).mpr ht.1
  have hu := (div_lt_iff₀ hh).mpr ht.2
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hp)).mpr ⟨hp,hu⟩

variable {g : Gas} {J : ℝ → ℝ} {n : ℕ}

def prob (g : Gas) (J : ℝ → ℝ) (n : ℕ) (z : ℝ) := mesh g J n * trunc n z

theorem permit (hg : Initial g) (hj : Injection J) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ n)
    {μ : Measure V} (h : State g J t μ) : Permit (μ.real univ) (prob g J n) := by
  have h0 := hj.2.1 (show (0:ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  rw [hj.2.2] at h0
  have hm : 0 < μ.real univ := h.mass_eq.symm ▸ add_pos_of_pos_of_nonneg hg.2.2.2.1 h0
  have hb : μ.real univ ≤ 1 + |mass g + J n| := by
    have he := hj.2.1 (show t ∈ Ici 0 from ht) (show (n:ℝ) ∈ Ici 0 from ht.trans hu) hu
    linarith only [he,h.mass_eq,le_abs_self (mass g + J n)]
  refine ⟨hm,measurable_const.mul (trunc_meas n),fun z =>
    ⟨mul_nonneg (mesh_pos _ _ _).le (trunc_bounds _ _).1,?_⟩⟩
  calc
    prob g J n z ≤ mesh g J n * ((n:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (trunc_bounds _ _).2 (mesh_pos _ _ _).le
    _ = (1 + |mass g + J n|)⁻¹ := by unfold mesh scale; field_simp
    _ ≤ _ := by simpa only [one_div] using one_div_le_one_div_of_le hm hb

def seq (g : Gas) (J : ℝ → ℝ) (n : ℕ) : ℕ → Measure V
  | 0 => law g
  | i+1 => step (seq g J n i) (prob g J n)
      (J (((i:ℝ)+1)*mesh g J n) - J ((i:ℝ)*mesh g J n))

def path (g : Gas) (J : ℝ → ℝ) (n : ℕ) (t : ℝ) := seq g J n (index (mesh g J n) t)

theorem seq_state (hg : Initial g) (hj : Injection J) (i : ℕ)
    (hi : (i:ℝ)*mesh g J n ≤ n) : State g J ((i:ℝ)*mesh g J n) (seq g J n i) := by
  induction i with
  | zero => simpa [seq] using initial_state hg hj
  | succ i ih =>
    rw [Nat.cast_succ] at hi ⊢
    have hp := mesh_pos g J n
    have h0 : 0 ≤ (i:ℝ) * mesh g J n := by positivity
    have hl : (i:ℝ)*mesh g J n ≤ ((i:ℝ)+1)*mesh g J n := by linarith
    have hs := ih (hl.trans hi)
    let : IsFiniteMeasure (seq g J n i) := hs.fin
    rw [seq]
    exact advance hs (permit hg hj h0 (hl.trans hi) hs)
      (hj.2.1 h0 (h0.trans hl) hl)

theorem path_state (hg : Initial g) (hj : Injection J) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ n) :
    State g J (stamp (mesh g J n) t) (path g J n t) :=
  seq_state hg hj _ ((stamp_bounds (mesh_pos g J n) ht).2.1.trans hu)

end Approx

end Matter
end

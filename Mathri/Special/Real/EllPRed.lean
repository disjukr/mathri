/-
The reduction of the amplitude of `Π(n, φ)` (`Mathri.Special.Real.EllP`) by multiples of `π`, principal values included, for
`m < 1`: where the limits exist, `Π(n, kπ + r) = 2k·Π(n, π/2) + Π(n, r)` (`incP_shift`), and `Π(n, -r) = -Π(n, r)` (`incP_neg`).
The integral without the neighbourhoods of the poles has these properties at each `ε`, as its integrand is a bounded function of
`sin²θ`.
-/
module

public import Mathri.Special.Real.EllP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Filter Topology

variable {n m r A B : ℝ}

/-- The integrand of `cutP` as a function of `sin²`. -/
private noncomputable def gC (n m ε s : ℝ) : ℝ := if |1 - n * s| < ε then 0 else ((1 - n * s) * √(1 - m * s))⁻¹

private theorem gC_int (m1 : m < 1) {ε : ℝ} (e0 : 0 < ε) (a b : ℝ) :
    IntervalIntegrable (fun θ => gC n m ε (sin θ ^ 2)) MeasureTheory.volume a b := by
  have q : ∀ θ : ℝ, 0 < min 1 (1 - m) ∧ min 1 (1 - m) ≤ 1 - m * sin θ ^ 2 := fun θ => by
    refine ⟨lt_min one_pos (by linarith only [m1]), ?_⟩
    rcases le_total 0 m with k | k
    · have := mul_le_mul_of_nonneg_left (sin_sq_le_one θ) k; exact (min_le_right _ _).trans (by linarith only [this])
    · have := mul_nonneg (neg_nonneg.2 k) (sq_nonneg (sin θ)); exact (min_le_left _ _).trans (by linarith only [this])
  refine (intervalIntegrable_const (c := (ε * √(min 1 (1 - m)))⁻¹)).mono_fun' ?_ (MeasureTheory.ae_of_all _ fun θ => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold gC
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const (by fun_prop)
  · have d0 := Real.sqrt_pos.2 (q θ).1
    have d1 := Real.sqrt_le_sqrt (q θ).2
    unfold gC
    beta_reduce
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (1 - m * sin θ ^ 2))]
      exact inv_anti₀ (by positivity) (mul_le_mul (not_lt.1 h) d1 d0.le (abs_nonneg _))

private theorem gC_shift {g : ℝ → ℝ} (ii : ∀ a b : ℝ, IntervalIntegrable (fun θ => g (sin θ ^ 2)) MeasureTheory.volume a b) (k : ℤ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..k * π + r, g (sin θ ^ 2) = 2 * k * (∫ θ in (0 : ℝ)..π / 2, g (sin θ ^ 2)) + ∫ θ in (0 : ℝ)..r, g (sin θ ^ 2) := by
  have per : Function.Periodic (fun θ => g (sin θ ^ 2)) π := fun θ => by simp [sin_add_pi]
  have h1 := per.intervalIntegral_add_zsmul_eq k 0 (fun a b => ii a b)
  have h2 : ∫ θ in (0 : ℝ)..π, g (sin θ ^ 2) = 2 * ∫ θ in (0 : ℝ)..π / 2, g (sin θ ^ 2) := by
    rw [← integral_add_adjacent_intervals (ii 0 (π / 2)) (ii (π / 2) π)]
    have := integral_comp_sub_left (a := 0) (b := π / 2) (fun θ => g (sin θ ^ 2)) π
    simp only [sin_pi_sub, sub_zero] at this
    rw [show π - π / 2 = π / 2 by ring] at this
    rw [← this]; ring
  have h3 : ∫ θ in (k * π : ℝ)..k * π + r, g (sin θ ^ 2) = ∫ θ in (0 : ℝ)..r, g (sin θ ^ 2) := by
    have e := integral_comp_add_left (a := 0) (b := r) (fun θ => g (sin θ ^ 2)) (k * π)
    have p := per.int_mul k
    rw [add_zero] at e
    rw [← e]
    refine integral_congr fun θ _ => ?_
    have := p θ
    simp only [add_comm] at this ⊢
    exact this
  simp only [zero_add, zsmul_eq_mul] at h1
  rw [← integral_add_adjacent_intervals (ii 0 (k * π)) (ii _ _), h1, h2, h3]; ring

/-- The integrand of `cutP` is integrable. -/
theorem cutP_int (m1 : m < 1) {ε : ℝ} (e0 : 0 < ε) (a b : ℝ) :
    IntervalIntegrable (fun θ => if |1 - n * sin θ ^ 2| < ε then 0 else piI n m θ) MeasureTheory.volume a b := gC_int m1 e0 a b

/-- **The reduction of `Π`.** -/
theorem cutP_shift (m1 : m < 1) (hA : Tendsto (cutP n m (π / 2)) (𝓝[>] 0) (𝓝 A)) (hB : Tendsto (cutP n m r) (𝓝[>] 0) (𝓝 B)) (k : ℤ) :
    Tendsto (cutP n m (k * π + r)) (𝓝[>] 0) (𝓝 (2 * k * A + B)) := by
  refine ((hA.const_mul (2 * (k : ℝ))).add hB).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gC_shift (g := gC n m ε) (gC_int m1 hε) k r).symm

theorem incP_shift (m1 : m < 1) (hA : Tendsto (cutP n m (π / 2)) (𝓝[>] 0) (𝓝 A)) (hB : Tendsto (cutP n m r) (𝓝[>] 0) (𝓝 B)) (k : ℤ) :
    incP n m (k * π + r) = 2 * k * A + B := incP_eq (cutP_shift m1 hA hB k)

theorem cutP_neg (n m r ε : ℝ) : cutP n m (-r) ε = -cutP n m r ε := by
  have := integral_comp_neg (a := 0) (b := r) (fun θ => gC n m ε (sin θ ^ 2))
  simp only [sin_neg, neg_sq, neg_zero] at this
  change ∫ θ in (0 : ℝ)..-r, gC n m ε (sin θ ^ 2) = -∫ θ in (0 : ℝ)..r, gC n m ε (sin θ ^ 2)
  rw [this, integral_symm]

theorem incP_neg (hB : Tendsto (cutP n m r) (𝓝[>] 0) (𝓝 B)) : incP n m (-r) = -B :=
  incP_eq (hB.neg.congr fun ε => (cutP_neg n m r ε).symm)

end Mathri.Real

/-
The series of `R(e) = ∫₀¹ du/(1 + e u²)` (`Mathri.Real.rcI`) to any order, `|e| < 1` (`rcI_taylor`), and the arc tangent by it
(`arctan_rcI`).
-/
module

public import Mathri.Special.Real.EllPArg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathri.Special.Real.EllSer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

/-- The terms of the series below the order `n`. -/
noncomputable def rcT (n : ℕ) (e : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-e) ^ k / (2 * k + 1)

/-- **The series of `R`.** -/
theorem rcI_taylor {e : ℝ} (h : |e| < 1) (n : ℕ) : |rcI e - rcT n e| ≤ |e| ^ n / (1 - |e|) / (2 * n + 1) := by
  have d0 : 0 < 1 - |e| := by linarith only [h]
  have q : ∀ u ∈ Icc (0 : ℝ) 1, 1 - |e| ≤ 1 + e * u ^ 2 := fun u hu => by
    have a := pow_le_one₀ hu.1 hu.2 (n := 2)
    have b := sq_nonneg u
    have c := (abs_le.1 ((abs_mul e (u ^ 2)).trans_le (mul_le_mul_of_nonneg_left ((abs_of_nonneg b).le.trans a) (abs_nonneg _)))).1
    linarith only [a, c]
  have := EllSer.int_err (f := fun u => (1 + e * u ^ 2)⁻¹) (g := fun u => ∑ k ∈ Finset.range n, (-(e * u ^ 2)) ^ k)
    (δ := |e| ^ n / (1 - |e|)) (n := 2 * n) (ContinuousOn.inv₀ (by fun_prop) fun u hu => (d0.trans_le (q u hu)).ne')
    (by fun_prop) fun u hu => by
      have p := q u hu
      have p0 : 0 < 1 + e * u ^ 2 := d0.trans_le p
      have k : (1 + e * u ^ 2)⁻¹ - ∑ k ∈ Finset.range n, (-(e * u ^ 2)) ^ k = (-e) ^ n * u ^ (2 * n) / (1 + e * u ^ 2) := by
        have g := geom_sum_mul (-(e * u ^ 2)) n
        rw [eq_div_iff p0.ne', sub_mul, inv_mul_cancel₀ p0.ne', pow_mul, ← mul_pow, neg_mul]
        linear_combination g
      rw [k, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos p0, abs_of_nonneg (pow_nonneg hu.1 _), div_mul_eq_mul_div]
      exact div_le_div₀ (by have := pow_nonneg hu.1 (2 * n); positivity) le_rfl d0 p
  have e2 : ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range n, (-(e * u ^ 2)) ^ k = rcT n e := by
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun u : ℝ => (-(e * u ^ 2)) ^ k) = fun u => (-e) ^ k * u ^ (2 * k) by funext u; rw [← neg_mul, mul_pow, pow_mul],
      intervalIntegral.integral_const_mul, integral_pow]
    push_cast; simp; ring
  rw [e2] at this
  refine this.trans (le_of_eq (by push_cast; ring))

/-- **The arc tangent.** -/
theorem arctan_rcI (t : ℝ) : arctan t = t * rcI (t ^ 2) := by
  have := kA_eq 1 t
  rw [one_mul] at this
  rw [← this]
  unfold kA
  simp

end Mathri.Real

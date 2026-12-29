/-
`Ci(x) = sin(x)/x` up to `2/x²` (`ci_huge`), by `|f(x) - 1/x|, |g(x)| ≤ 1/x²`.
-/
module

public import Mathri.Special.Real.SinInt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.Special.SinInt

open MeasureTheory Set

private theorem t_int {x : ℝ} (hx : 0 < x) : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(x * t)) = 1 / x ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hx
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  simp only [Real.rpow_one] at h
  rw [h, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [show ((1 : ℕ) : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem t_ion {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t => t * Real.exp (-(x * t))) (Ioi 0) := by
  by_contra h
  have := t_int hx
  rw [integral_undef h] at this
  have p : 0 < 1 / x ^ 2 := by positivity
  linarith only [this, p]

private theorem lap_sq {h : ℝ → ℝ} (hh : ∀ t, 0 < t → |h t| ≤ t) {x : ℝ} (hx : 0 < x) : |lap h x| ≤ 1 / x ^ 2 := by
  rw [← t_int hx, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (t_ion hx) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hh t ht) (Real.exp_pos _).le

theorem gR_le {x : ℝ} (hx : 0 < x) : |gR x| ≤ 1 / x ^ 2 := lap_sq (fun t ht => by
  have p : 0 < 1 + t ^ 2 := by positivity
  rw [abs_of_pos (by positivity), div_le_iff₀ p]
  have : 0 < t * t ^ 2 := by positivity
  linarith only [this]) hx

theorem fR_le {x : ℝ} (hx : 0 < x) : |fR x - 1 / x| ≤ 1 / x ^ 2 := by
  have h := lap_sq (h := fun t => 1 / (1 + t ^ 2) - 1) (fun t ht => by
    have p : 0 < 1 + t ^ 2 := by positivity
    have q : 1 / (1 + t ^ 2) ≤ 1 := by rw [div_le_one p]; have := sq_nonneg t; linarith only [this]
    rw [abs_of_nonpos (by linarith only [q]), neg_sub, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ p]
    have h1 := sq_nonneg (t - 1 / 2)
    have h2 : 0 < t ^ 3 := by positivity
    have h3 : (1 - t) * (1 + t ^ 2) = 1 - t * (1 - t + t ^ 2) := by ring
    have h4 : 0 ≤ t * (1 - t + t ^ 2) := mul_nonneg ht.le (by linarith only [h1])
    linarith only [h3, h4]) hx
  have e0 : ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) = 1 / x := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hx
    simpa using h
  have i0 : IntegrableOn (fun t => Real.exp (-(x * t))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at e0
    have p : 0 < 1 / x := by positivity
    linarith only [e0, p]
  have i1 : IntegrableOn (fun t => (1 / (1 + t ^ 2) - 1) * Real.exp (-(x * t))) (Ioi 0) := by
    refine (t_ion hx).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    · refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_const.div (by fun_prop) fun t => ?_).sub continuous_const).mul (by fun_prop)
      positivity
    · have ht : 0 < t := ht
      have p : 0 < 1 + t ^ 2 := by positivity
      have q : 1 / (1 + t ^ 2) ≤ 1 := by rw [div_le_one p]; have := sq_nonneg t; linarith only [this]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [abs_of_nonpos (by linarith only [q]), neg_sub, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ p]
      have h1 := sq_nonneg (t - 1 / 2)
      have h3 : (1 - t) * (1 + t ^ 2) = 1 - t * (1 - t + t ^ 2) := by ring
      have h4 : 0 ≤ t * (1 - t + t ^ 2) := mul_nonneg ht.le (by linarith only [h1])
      linarith only [h3, h4]
  have e : fR x - 1 / x = lap (fun t => 1 / (1 + t ^ 2) - 1) x := by
    unfold fR lap
    rw [← e0, ← sub_eq_zero]
    rw [show (fun t : ℝ => 1 / (1 + t ^ 2) * Real.exp (-(x * t))) = fun t => (1 / (1 + t ^ 2) - 1) * Real.exp (-(x * t)) + Real.exp (-(x * t)) from
      funext fun t => by ring, integral_add i1 i0]
    ring
  rw [e]; exact h

/-- **`Ci` of large numbers.** -/
theorem ci_huge {x : ℝ} (hx : 0 < x) : |ciR x - Real.sin x / x| ≤ 2 / x ^ 2 := by
  rw [ciR_eq_aux hx, show fR x * Real.sin x - gR x * Real.cos x - Real.sin x / x = (fR x - 1 / x) * Real.sin x + -(gR x * Real.cos x) by ring]
  refine (abs_add_le _ _).trans ?_
  have p : 0 ≤ 1 / x ^ 2 := by positivity
  have h1 : |(fR x - 1 / x) * Real.sin x| ≤ 1 / x ^ 2 * 1 := by
    rw [abs_mul]; exact mul_le_mul (fR_le hx) (Real.abs_sin_le_one x) (abs_nonneg _) p
  have h2 : |gR x * Real.cos x| ≤ 1 / x ^ 2 * 1 := by
    rw [abs_mul]; exact mul_le_mul (gR_le hx) (Real.abs_cos_le_one x) (abs_nonneg _) p
  rw [abs_neg]
  have e : 2 / x ^ 2 = 1 / x ^ 2 * 1 + 1 / x ^ 2 * 1 := by ring
  rw [e]; exact add_le_add h1 h2

end Mathri.Special.SinInt

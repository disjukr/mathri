/-
`e^t - 1` at a perturbed argument: a relative error of `t` moves it by no more than about `(1 + |t|)` times
that error, relatively (`expm1_arg`), for either sign.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Mathri.Special.Powm1

private theorem mul_exp_le (t : ℝ) : |t| * Real.exp t ≤ (1 + |t|) * |Real.exp t - 1| := by
  have e0 := Real.exp_pos t
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by have := Real.add_one_le_exp t; linarith)]
    have := Real.add_one_le_exp t
    nlinarith only [this, e0]
  · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [h1])]
    have h2 := Real.add_one_le_exp (-t)
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_right h2 e0.le
    rw [h3] at h4
    nlinarith only [h4, h1, h, e0]

/-- **A perturbed argument**, the change at most 1. -/
theorem expm1_arg {t T d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η) (h : |T - t| ≤ d * |t| + η) (h1 : |T - t| ≤ 1) :
    |(Real.exp T - 1) - (Real.exp t - 1)| ≤
      2 * d * ((1 + |t|) * |Real.exp t - 1|) + 2 * η * (|Real.exp t - 1| + 1) := by
  have e0 := Real.exp_pos t
  have k := Real.abs_exp_sub_one_le h1
  have e : (Real.exp T - 1) - (Real.exp t - 1) = Real.exp t * (Real.exp (T - t) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one, add_sub_cancel]; ring
  rw [e, abs_mul, abs_of_pos e0]
  have m := mul_le_mul_of_nonneg_left (mul_exp_le t) (by linarith only [hd] : (0 : ℝ) ≤ 2 * d)
  have k2 := mul_le_mul_of_nonneg_left (k.trans (by linarith only [h] : 2 * |T - t| ≤ 2 * (d * |t| + η))) e0.le
  have k3 : Real.exp t ≤ |Real.exp t - 1| + 1 := by linarith only [le_abs_self (Real.exp t - 1)]
  have k4 := mul_le_mul_of_nonneg_left k3 (by linarith only [hη] : (0 : ℝ) ≤ 2 * η)
  linarith only [m, k2, k4]

end Mathri.Special.Powm1

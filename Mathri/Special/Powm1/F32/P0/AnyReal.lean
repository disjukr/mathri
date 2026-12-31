/-
The roundings of `e^c - 1` in `mathri_powm1f_p0_any` (`Mathri.Special.Powm1.F32.P0.Any`), on reals:
`c + c²/2` near `0` (`small_real`), `E - 1` with `E ≈ e^c` away from it (`big_real`).
-/
module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Powm1.F32.P0.Any

/-- `T + T²/2`, rounded. -/
theorem small_real {X C2 H R n : ℝ} (hX : |X| ≤ 1 / 2 ^ 19) (n0 : 0 ≤ n)
    (n1 : n ≤ 1 / 2 ^ 920) (h2 : |C2 - X * X| ≤ 1 / 2 ^ 52 * |X * X| + n)
    (h3 : |H - C2 * (1 / 2)| ≤ 1 / 2 ^ 52 * |C2 * (1 / 2)| + n)
    (h4 : |R - (X + H)| ≤ 1 / 2 ^ 52 * |X + H| + n) :
    |R - (Real.exp X - 1)| ≤ 1 / 2 ^ 29 * |Real.exp X - 1| + 1 / 2 ^ 900 := by
  have X0 := abs_nonneg X
  have X1 : |X| ≤ 1 := hX.trans (by norm_num)
  have XX : |X * X| ≤ 1 / 2 ^ 19 * |X| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hX X0
  have c1 : |C2 - X * X| ≤ 1 / 2 ^ 71 * |X| + n := by
    have := mul_le_mul_of_nonneg_left XX (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [h2, this]
  have c2 : |C2 * (1 / 2)| ≤ 1 / 2 ^ 19 * |X| + n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub_abs_le_abs_sub C2 (X * X)
    linarith only [this, c1, XX, X0, n0]
  have c3 : |H - X * X / 2| ≤ 1 / 2 ^ 69 * |X| + 2 * n := by
    have a := abs_sub_le H (C2 * (1 / 2)) (X * X / 2)
    rw [show C2 * (1 / 2) - X * X / 2 = (C2 - X * X) * (1 / 2) by ring, abs_mul (C2 - X * X),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a
    have := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [a, h3, c1, this, X0, n0]
  have c4 : |X + H| ≤ 2 * |X| + 2 * n := by
    have a := abs_add_le X H
    have b := abs_sub_abs_le_abs_sub H (X * X / 2)
    have e : |X * X / 2| = |X * X| / 2 := by rw [abs_div, abs_two]
    linarith only [a, b, e, c3, XX, X0]
  have c5 : |R - (X + X * X / 2)| ≤ 1 / 2 ^ 50 * |X| + 4 * n := by
    have a := abs_sub_le R (X + H) (X + X * X / 2)
    rw [add_sub_add_left_eq_sub] at a
    have := mul_le_mul_of_nonneg_left c4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [a, h4, this, c3, X0, n0]
  have tay : |Real.exp X - 1 - (X + X * X / 2)| ≤ 1 / 2 ^ 38 * |X| := by
    have h := Real.exp_bound X1 (n := 3) (by norm_num)
    rw [show ∑ i ∈ Finset.range 3, X ^ i / (i.factorial : ℝ) = 1 + X + X * X / 2 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring] at h
    rw [show Real.exp X - 1 - (X + X * X / 2) = Real.exp X - (1 + X + X * X / 2) by ring]
    refine h.trans ?_
    have k : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ 1 := by
      norm_num [Nat.factorial]
    refine (mul_le_of_le_one_right (by positivity) k).trans ?_
    have k2 : |X| * |X| ≤ 1 / 2 ^ 38 := by
      refine (mul_le_mul hX hX X0 (by positivity)).trans (by norm_num)
    rw [show |X| ^ 3 = |X| * |X| * |X| by ring]
    exact mul_le_mul_of_nonneg_right k2 X0
  have low : |X| / 2 ≤ |Real.exp X - 1| := by
    have a := abs_sub_abs_le_abs_sub (X + X * X / 2) (Real.exp X - 1)
    rw [abs_sub_comm (X + X * X / 2)] at a
    have b := abs_sub_abs_le_abs_sub X (-(X * X / 2))
    rw [abs_neg, sub_neg_eq_add, abs_div, abs_two] at b
    have s1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 19 ≤ 1 / 2 ^ 3 by norm_num) X0
    have s2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 38 ≤ 1 / 2 ^ 3 by norm_num) X0
    linarith only [a, b, tay, XX, s1, s2, X0]
  have a := abs_sub_le R (X + X * X / 2) (Real.exp X - 1)
  rw [abs_sub_comm (X + X * X / 2)] at a
  have q : 4 * n ≤ 1 / 2 ^ 900 := by
    have : (4 : ℝ) * (1 / 2 ^ 920) ≤ 1 / 2 ^ 900 := by norm_num
    linarith only [this, n1]
  have s := mul_le_mul_of_nonneg_left low (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 29)
  have t : (1 : ℝ) / 2 ^ 50 * |X| + 1 / 2 ^ 38 * |X| ≤ 1 / 2 ^ 29 * (|X| / 2) := by
    rw [← add_mul, show (1 : ℝ) / 2 ^ 29 * (|X| / 2) = 1 / 2 ^ 30 * |X| by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) X0
  generalize (1 : ℝ) / 2 ^ 900 = w at *
  linarith only [a, c5, tay, q, s, t]

/-- `E - 1`, rounded, away from `0`. -/
theorem big_real {X E R n : ℝ} (hX : 1 / 2 ^ 21 ≤ |X|)
    (n1 : n ≤ 1 / 2 ^ 920) (h2 : |E - Real.exp X| ≤ 5 / 2 ^ 54 * Real.exp X)
    (h3 : |R - (E - 1)| ≤ 1 / 2 ^ 52 * |E - 1| + n) :
    |R - (Real.exp X - 1)| ≤ 1 / 2 ^ 29 * |Real.exp X - 1| + 1 / 2 ^ 900 := by
  have low : 1 / 2 ^ 22 ≤ |Real.exp X - 1| := by
    rcases le_total 0 X with h | h
    · rw [abs_of_nonneg h] at hX
      have a := Real.add_one_le_exp X
      have b : (1 : ℝ) / 2 ^ 22 ≤ 1 / 2 ^ 21 := by norm_num
      exact le_trans (by linarith only [a, b, hX]) (le_abs_self _)
    · rw [abs_of_nonpos h] at hX
      have a := Real.exp_le_exp.2 (show X ≤ -(1 / 2 ^ 21) by linarith only [hX])
      have b := Real.add_one_le_exp (1 / 2 ^ 21 : ℝ)
      have c : Real.exp (-(1 / 2 ^ 21 : ℝ)) ≤ 1 - 1 / 2 ^ 22 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        have d := mul_le_mul_of_nonneg_left b
          (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 22 by norm_num)
        exact le_trans (by norm_num) d
      rw [abs_sub_comm]
      exact le_trans (by linarith only [a, c]) (le_abs_self _)
  set F := Real.exp X - 1 with hF
  have eF : Real.exp X = F + 1 := by rw [hF]; ring
  have p := Real.exp_pos X
  have F0 := abs_nonneg F
  have eb : Real.exp X ≤ (2 ^ 22 + 1) * |F| := by
    have := mul_le_mul_of_nonneg_left low (by positivity : (0 : ℝ) ≤ 2 ^ 22)
    rw [show (2 : ℝ) ^ 22 * (1 / 2 ^ 22) = 1 by norm_num] at this
    linarith only [eF, this, le_abs_self F]
  have d : |E - 1 - F| ≤ 5 / 2 ^ 54 * ((2 ^ 22 + 1) * |F|) := by
    rw [show E - 1 - F = E - Real.exp X by rw [hF]; ring]
    exact h2.trans (mul_le_mul_of_nonneg_left eb (by positivity))
  rw [← mul_assoc] at d
  have d2 : |E - 1 - F| ≤ 1 / 2 ^ 29 * (3 / 4) * |F| :=
    d.trans (mul_le_mul_of_nonneg_right (by norm_num) F0)
  have e1 : |E - 1| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub (E - 1) F
    have k := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 29 * (3 / 4) ≤ 1 by norm_num) F0
    linarith only [this, d2, k]
  have a := abs_sub_le R (E - 1) F
  have k := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have k2 := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 29 * (3 / 4) + 1 / 2 ^ 52 * 2 ≤ 1 / 2 ^ 29 by norm_num) F0
  have q : n ≤ 1 / 2 ^ 900 := n1.trans (by norm_num)
  generalize (1 : ℝ) / 2 ^ 900 = w at *
  linarith only [a, h3, k, k2, d2, q]

end Mathri.Special.Powm1.F32.P0.Any

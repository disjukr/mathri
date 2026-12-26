/-
`x^n` for `|n| > 2^53`, what the axioms `Mathri.TMD.pown_tmd` and `Mathri.TMD.pown_in_tmd` do not say:

* `pow_near_range`: where a midpoint or a positive binary64 is within `2^-248·x^n` of `x^n`, `n·log2 x`
  is in the range they cover;
* `big_int`: a binary64 `y` with `|y| > 2^53` is an integer;
* `big_lt`: for `x ≠ 1`, `|y·log2 x| ≤ 1100` leaves only `|y| < 2^63`, a 64-bit integer.

With these, the search for `pown` serves `pow` and `powr` too.
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Log2
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Where a number from `2^-1075` to `2^1024` lies within `2^-248·x^n` of `x^n`, `n·log2 x` is in the
range of the searches. -/
theorem pow_near_range {x : ℝ} (hx : 0 < x) {n : ℤ} {m : ℝ} (h1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ m)
    (h2 : m ≤ (2 : ℝ) ^ (1024 : ℤ)) (h : |x ^ n - m| < x ^ n / 2 ^ 248) :
    -1077 ≤ (n : ℝ) * Real.logb 2 x ∧ (n : ℝ) * Real.logb 2 x ≤ 1025 := by
  have hs : 0 < x ^ n := zpow_pos hx n
  obtain ⟨a, b⟩ := abs_lt.1 h
  have q : x ^ n / 2 ^ 248 ≤ x ^ n / 4 :=
    div_le_div_of_nonneg_left hs.le (by norm_num) (by norm_num)
  rw [show (n : ℝ) * Real.logb 2 x = Real.logb 2 (x ^ n) by
    unfold Real.logb; rw [Real.log_zpow, mul_div_assoc]]
  constructor
  · rw [Real.le_logb_iff_rpow_le one_lt_two hs, show (-1077 : ℝ) = ((-1077 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    have e : (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (2 : ℤ) * 2 ^ (-1077 : ℤ) :=
      zpow_add₀ two_ne_zero 2 (-1077)
    have p : (0 : ℝ) < 2 ^ (-1077 : ℤ) := zpow_pos two_pos _
    rw [e, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h1
    linarith only [h1, a, q, p, hs]
  · rw [Real.logb_le_iff_le_rpow one_lt_two hs, show (1025 : ℝ) = ((1025 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    have e : (2 : ℝ) ^ (1025 : ℤ) = 2 ^ (1 : ℤ) * 2 ^ (1024 : ℤ) := zpow_add₀ two_ne_zero 1 1024
    rw [e, zpow_one]
    linarith only [h2, b, q, hs]

/-- A binary64 beyond `2^53` is an integer. -/
theorem big_int {y : ℝ} (hy : OnGrid y) (h : 2 ^ 53 < |y|) : ∃ n : ℤ, y = n := by
  obtain ⟨M, e, rfl, hM, -⟩ := hy
  have he : 0 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have h2 : |(M : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hM
    rw [abs_mul, abs_of_pos (zpow_pos two_pos e : (0 : ℝ) < 2 ^ e)] at h
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (M : ℝ))
    linarith only [h, h2, h3]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
  exact ⟨M * 2 ^ k, by push_cast; rw [zpow_natCast]⟩

/-- For a binary64 `x ≠ 1`, `|y·log2 x| ≤ 1100` only for `|y| < 2^63`: `|log2 x| > 2^-53·1.3`. -/
theorem big_lt {x y : ℝ} (hx : OnGrid x) (hpos : 0 < x) (h1 : x ≠ 1)
    (hyL : |y * Real.logb 2 x| ≤ 1100) : |y| < 2 ^ 63 := by
  have hl : (9 / 10 : ℝ) / 2 ^ 53 ≤ |Real.log x| := by
    rcases grid_near_one hx h1 with h | h
    · have a := Real.one_sub_inv_le_log_of_pos hpos
      have b : x⁻¹ ≤ (1 + 2 ^ (-52 : ℤ) : ℝ)⁻¹ := inv_anti₀ (by positivity) h
      have c : (1 + 2 ^ (-52 : ℤ) : ℝ)⁻¹ ≤ 1 - 9 / 10 / 2 ^ 53 := by norm_num
      exact le_trans (by linarith only [a, b, c]) (le_abs_self _)
    · have a := Real.log_le_sub_one_of_pos hpos
      have c : (1 : ℝ) - 2 ^ (-53 : ℤ) ≤ 1 - 9 / 10 / 2 ^ 53 := by norm_num
      exact le_trans (by linarith only [a, h.trans c]) (neg_le_abs _)
  have hd : Real.logb 2 x * Real.log 2 = Real.log x := (Mathri.Real.log_eq_logb2 x).symm
  have h2 := Real.log_two_lt_d9
  have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : |y| * |Real.log x| ≤ 1100 * Real.log 2 := by
    rw [← hd, ← abs_mul, ← mul_assoc, abs_mul, abs_of_pos h3]
    exact mul_le_mul_of_nonneg_right hyL h3.le
  by_contra hc
  have h5 := mul_le_mul (not_lt.1 hc) hl (by positivity) (abs_nonneg y)
  norm_num at h5
  linarith only [h5, h4, h2]

end Mathri.Pow

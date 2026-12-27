/-
For the error of `Mathri.Sinh.shaPoly` (`PolySpec`): the real analysis, the Taylor polynomial of `sinh`
and the sum of the rounding errors.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.PolyFn
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.NoFma Finset
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

namespace Poly

/-- `sinh a` against its Taylor polynomial of degree 15, for `0 ≤ a ≤ 1`. -/
theorem sinh_taylor15 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 * (1 / 120 + a ^ 2 * (1 / 5040 + a ^ 2 * (1 / 362880 +
      a ^ 2 * (1 / 39916800 + a ^ 2 * (1 / 6227020800 + a ^ 2 * (1 / 1307674368000)))))))| ≤
      a ^ 17 / 2 ^ 48 := by
  have e1 := Real.exp_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1) (n := 17) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 17)
    (by norm_num)
  have s1 : ∑ i ∈ range 17, a ^ i / (i.factorial : ℝ) = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 +
      a ^ 4 / 24 + a ^ 5 / 120 + a ^ 6 / 720 + a ^ 7 / 5040 + a ^ 8 / 40320 + a ^ 9 / 362880 +
      a ^ 10 / 3628800 + a ^ 11 / 39916800 + a ^ 12 / 479001600 + a ^ 13 / 6227020800 +
      a ^ 14 / 87178291200 + a ^ 15 / 1307674368000 + a ^ 16 / 20922789888000 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  have s2 : ∑ i ∈ range 17, (-a) ^ i / (i.factorial : ℝ) = 1 - a + a ^ 2 / 2 - a ^ 3 / 6 +
      a ^ 4 / 24 - a ^ 5 / 120 + a ^ 6 / 720 - a ^ 7 / 5040 + a ^ 8 / 40320 - a ^ 9 / 362880 +
      a ^ 10 / 3628800 - a ^ 11 / 39916800 + a ^ 12 / 479001600 - a ^ 13 / 6227020800 +
      a ^ 14 / 87178291200 - a ^ 15 / 1307674368000 + a ^ 16 / 20922789888000 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s1, abs_of_nonneg h0] at e1
  rw [s2, abs_neg, abs_of_nonneg h0] at e2
  have k : a ^ 17 * (((17 : ℕ).succ : ℝ) / ((Nat.factorial 17 : ℝ) * (17 : ℕ))) ≤
      a ^ 17 / 2 ^ 48 := by
    rw [div_eq_mul_one_div (a ^ 17)]
    exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (pow_nonneg h0 17)
  have a1 := abs_le.1 (e1.trans k)
  have a2 := abs_le.1 (e2.trans k)
  generalize a ^ 17 / 2 ^ 48 = t at a1 a2 ⊢
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2]

/-- The sum of the errors: `U = 2^-52`, `A2 = a²`. -/
theorem total {a A2 U y al W0 c1 m2 c c3 tail e l h p d P T v C6h : ℝ}
    (ha : 0 < a) (hA : A2 = a ^ 2) (hA1 : A2 ≤ 1 / 4) (hU : U = 1 / 2 ^ 52)
    (hsplit : p + y * (1 / 6 - C6h) + al * W0 / 6 = a ^ 3 / 6)
    (hv : v = a + a ^ 3 / 6 + a ^ 5 * P + T)
    (h1 : |c1 - y * (1 / 6 - C6h)| ≤ U * (a * A2) / 100000)
    (h2 : |m2 - al * W0 / 6| ≤ 7 * U * (a * A2) / 4000)
    (hc : |c - (c1 + m2)| ≤ U * (a * A2) / 3000)
    (h3 : |c3 - a ^ 5 * P| ≤ 65 / 10 * U * (a * A2 ^ 2) / 120)
    (ht : |tail - (c + c3)| ≤ 1001 / 1000 * U * (a * A2 / 3000 + a * A2 ^ 2 / 119) +
      1 / 2 ^ 400)
    (htb : |tail| ≤ 1001 / 1000 * (a * A2 / 3000 + a * A2 ^ 2 / 119))
    (hd : d = h - a) (he : |e - (p - d)| ≤ a / 2 ^ 90) (heb : |e| ≤ a / 2 ^ 50)
    (hl : |l - (e + tail)| ≤ 1001 / 1000 / 2 ^ 52 * |e + tail| + 1 / 2 ^ 400)
    (hsm : 1 / 2 ^ 26 ≤ a)
    (hT : |T| ≤ a / 2 ^ 64) :
    |h + l - v| ≤ a * (U * (9 * A2 ^ 2 / 120 + A2 / 300) + 3 / 2 ^ 65) ∧ |l| ≤ a / 1000 := by
  have A0 : 0 ≤ A2 := by rw [hA]; positivity
  have aA : 0 ≤ a * A2 := mul_nonneg ha.le A0
  have aA2 : 0 ≤ a * A2 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have U0 : 0 ≤ U := by rw [hU]; positivity
  have U1 : U ≤ 1 / 1000000 := by rw [hU]; norm_num
  have m1 : a * A2 ≤ a / 4 := by
    have := mul_le_mul_of_nonneg_left hA1 ha.le; linarith only [this]
  have m2' : a * A2 ^ 2 ≤ a / 16 := by
    have : A2 ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ A0 hA1 2).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left this ha.le; linarith only [this]
  have etb : |e + tail| ≤ a / 2 ^ 50 + 1001 / 1000 * (a * A2 / 3000 + a * A2 ^ 2 / 119) :=
    (abs_add_le _ _).trans (add_le_add heb htb)
  have eU : (1001 / 1000 / 2 ^ 52 : ℝ) = 1001 / 1000 * U := by rw [hU]; ring
  rw [eU] at hl
  have hl' : |l - (e + tail)| ≤ 1001 / 1000 * U *
      (a / 2 ^ 50 + 1001 / 1000 * (a * A2 / 3000 + a * A2 ^ 2 / 119)) + 1 / 2 ^ 400 :=
    hl.trans (add_le_add (mul_le_mul_of_nonneg_left etb (by positivity)) le_rfl)
  have eta : (1 : ℝ) / 2 ^ 400 ≤ a / 2 ^ 100 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hsm (by positivity))
    norm_num
  constructor
  swap
  · have b := abs_le_of_sub hl
    have c' : 1001 / 1000 * U * |e + tail| ≤ 1 / 1000 * |e + tail| :=
      mul_le_mul_of_nonneg_right (by linarith only [U1]) (abs_nonneg _)
    have t : a / 2 ^ 50 ≤ a / 100000 := div_le_div_of_nonneg_left ha.le (by norm_num) (by norm_num)
    have t' : a / 2 ^ 100 ≤ a / 100000 :=
      div_le_div_of_nonneg_left ha.le (by norm_num) (by norm_num)
    linarith only [b, c', etb, t, t', eta, m1, m2', ha]
  have ev : h + l - v = (l - (e + tail)) + (e - (p - d)) + (tail - (c + c3)) + (c - (c1 + m2)) +
      (c1 - y * (1 / 6 - C6h)) + (m2 - al * W0 / 6) + (c3 - a ^ 5 * P) - T := by
    rw [hv, ← hsplit, hd]; ring
  have tri (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : |x1 + x2 + x3 + x4 + x5 + x6 + x7 - x8| ≤
      |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| := by
    have b0 := abs_sub (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
    have b1 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
    have b2 := abs_add_le (x1 + x2 + x3 + x4 + x5) x6
    have b3 := abs_add_le (x1 + x2 + x3 + x4) x5
    have b4 := abs_add4 x1 x2 x3 x4
    linarith only [b0, b1, b2, b3, b4]
  rw [ev]
  refine (tri _ _ _ _ _ _ _ _).trans ?_
  have UaA : 0 ≤ U * (a * A2) := mul_nonneg U0 aA
  have UaA2 : 0 ≤ U * (a * A2 ^ 2) := mul_nonneg U0 aA2
  have small : 1001 / 1000 * U * (a / 2 ^ 50) + a / 2 ^ 90 + a / 2 ^ 64 + 2 * (a / 2 ^ 100) ≤
      a * (3 / 2 ^ 65) := by
    have : 1001 / 1000 * U * (1 / 2 ^ 50) + 1 / 2 ^ 90 + 1 / 2 ^ 64 + 2 * (1 / 2 ^ 100) ≤
        (3 / 2 ^ 65 : ℝ) := by
      rw [hU]; norm_num
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith only [this]
  linarith only [hl', he, ht, hc, h1, h2, h3, hT, UaA, UaA2, small, eta]

end Poly

end Mathri.Sinh

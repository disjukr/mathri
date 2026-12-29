/-
The real side of the arm of the binary64 `invgd` from `0.79` on (`Mathri.Special.Invgd.F64.tan_log`): from
`m + ml` and `c` to `log(tan(u/2))`.
-/
module

public import Mathri.Special.Invgd.F64.Small
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 Mathri.Atan Mathri.Real Mathri.Special.Logcosh.F64 FloatLib.Floats
open Mathri.Special.Invgd (invgd)
open FloatLib.Floats.Formats.BinaryInterchange Mathri.Real.Cheb

/-! ## The arm from `0.79` on -/

/-- **The logarithm of the tangent**, on the reals: `m + ml ≈ (v/2)(1 + v²H(v²))` and `c ≈ (ml + (l/2)(1 + m²))/m`
give `log m + c = log(tan(u/2))` for `u ≈ v + l`. -/
theorem tan_log {v l u m ml c ht q : ℝ} (hq : q = v / 2) (hht : ht = v ^ 2 * pv Hc (v ^ 2))
    (v0 : 1 / 2 ^ 54 ≤ v) (v1 : v ≤ 781 / 1000) (hl : |l| ≤ v / 2 ^ 52) (hu : |u - (v + l)| ≤ 1 / 2 ^ 107)
    (mq : q ≤ m) (mup : m ≤ 42 / 100) (mlm : |ml| ≤ m * (1 / 2 ^ 52)) (lm : |l| ≤ m / 2 ^ 51)
    (E1q : |m + ml - q * (1 + ht)| ≤ q * (1 / 2 ^ 54))
    (E1m : |m + ml - q * (1 + ht)| ≤ m * (2095 / 10000 / 2 ^ 53))
    (cc : |c - (ml + l / 2 * (1 + m * m)) / m| ≤ 1 / 2 ^ 97)
    (c0b : |(ml + l / 2 * (1 + m * m)) / m| ≤ 1 / 2 ^ 50) :
    0 < Real.tan (u / 2) ∧ Real.tan (u / 2) ≤ 43 / 100 ∧ Real.tan (u / 2) ≤ 2 * m ∧
      |Real.log m + c - Real.log (Real.tan (u / 2))| ≤ 2116 / 10000 / 2 ^ 53 + 121 / 100 / 2 ^ 107 / v := by
  have vpos : 0 < v := lt_of_lt_of_le (by norm_num) v0
  have q0 : 0 < q := by rw [hq]; positivity
  have qup : q ≤ 3905 / 10000 := by rw [hq]; linarith only [v1]
  have m0 : 0 < m := lt_of_lt_of_le q0 mq
  set c0 := (ml + l / 2 * (1 + m * m)) / m with hc0
  set E1 := m + ml - q * (1 + ht) with hE1
  have mlb := abs_le.1 (mlm.trans_eq (show m * (1 / 2 ^ 52) = m / 2 ^ 52 by ring))
  -- the tangent
  set tx := Real.tan q with htx
  have q25 : |q| ≤ 2 / 5 := by rw [abs_of_pos q0]; linarith only [qup]
  set η := u - (v + l) with hη
  set d := (l + η) / 2 with hd
  have eu : u / 2 = q + d := by rw [hd, hη, hq]; ring
  have lv : |l| ≤ v * (1 / 2 ^ 52) := hl.trans_eq (by ring)
  have ηv : |η| ≤ v * (1 / 2 ^ 53) := by
    refine hu.trans ?_
    have := mul_le_mul_of_nonneg_right v0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    exact le_trans (by norm_num) this
  have db : |d| ≤ v * (1 / 2 ^ 52) := by
    rw [hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (abs_add_le _ _).trans ((add_le_add lv ηv).trans ?_)
    have n : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 53 ≤ 1 / 2 ^ 52 * 2 := by norm_num
    have := mul_le_mul_of_nonneg_left n vpos.le
    linarith only [this]
  have vm : v ≤ 2 * m := by
    have : v = 2 * q := by rw [hq]; ring
    linarith only [this, mq]
  have d10 : |d| ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_right v1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    exact db.trans (this.trans (by norm_num))
  have tl := tan_lin q25 d10
  rw [← eu, ← htx] at tl
  have dsq : 4 * d ^ 2 ≤ m * (1 / 2 ^ 99) := by
    have a1 : d ^ 2 ≤ (v * (1 / 2 ^ 52)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) db 2
    have a2 : v * v ≤ 2 * m * (781 / 1000) := mul_le_mul vm v1 vpos.le (by positivity)
    have e : (v * (1 / 2 ^ 52)) ^ 2 = v * v * (1 / 2 ^ 104) := by ring
    have a3 := mul_le_mul_of_nonneg_right a2 (show (0 : ℝ) ≤ 1 / 2 ^ 104 by positivity)
    have n : (4 : ℝ) * (2 * (781 / 1000) * (1 / 2 ^ 104)) ≤ 1 / 2 ^ 99 := by norm_num
    have a4 := mul_le_mul_of_nonneg_left n m0.le
    rw [e] at a1
    linarith only [a1, a3, a4]
  have aH := approxH (u := v) vpos (by rw [pow_two]; exact (mul_le_mul v1 v1 vpos.le (by norm_num)).trans (by norm_num))
  rw [← hq, ← hht, ← htx] at aH
  have aH' : |tx - q * (1 + ht)| ≤ m * (1 / 2 ^ 62) :=
    aH.trans ((div_le_div_of_nonneg_right mq (by positivity)).trans_eq (by ring))
  have tx0 : 0 ≤ tx := by
    rw [htx]
    exact (Real.tan_pos_of_pos_of_lt_pi_div_two q0 (by linarith only [qup, Real.pi_gt_three])).le
  have tx1 : tx ≤ 43 / 100 := by
    have a := (abs_le.1 aH').2
    have b := (abs_le.1 E1q).1
    have c := mlb.2
    have k := mul_le_mul_of_nonneg_right qup (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
    have k2 := mul_le_mul_of_nonneg_right mup (show (0 : ℝ) ≤ 1 / 2 ^ 62 by positivity)
    have k3 := mul_le_mul_of_nonneg_right mup (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (3905 : ℝ) / 10000 * (1 / 2 ^ 54) + 42 / 100 * (1 / 2 ^ 62) + 42 / 100 * (1 / 2 ^ 52) ≤
        1 / 1000 := by norm_num
    have c' : m / 2 ^ 52 = m * (1 / 2 ^ 52) := by ring
    rw [hE1] at b
    linarith only [a, b, c, c', k, k2, k3, n, mup]
  set R := Real.tan (u / 2) - m * (1 + c0) with hR
  have Rb : |R| ≤ m * (2115 / 10000 / 2 ^ 53) + 605 / 1000 * |η| := by
    have e : R = (Real.tan (u / 2) - tx - d * (1 + tx ^ 2)) + (tx - q * (1 + ht)) - E1 +
        l / 2 * ((tx - m) * (tx + m)) + η / 2 * (1 + tx ^ 2) := by
      have mc : m * (1 + c0) = m + ml + l / 2 * (1 + m * m) := by
        rw [hc0]; field_simp [m0.ne']; ring
      rw [hR, mc, hE1, hd]; ring
    have t1 : |Real.tan (u / 2) - tx - d * (1 + tx ^ 2)| ≤ m * (1 / 2 ^ 99) := tl.trans dsq
    have t4 : |l / 2 * ((tx - m) * (tx + m))| ≤ m * (1 / 2 ^ 100) := by
      have a1 : |tx - m| ≤ m * (1 / 2 ^ 50) := by
        have e : tx - m = (tx - q * (1 + ht)) - E1 + ml := by rw [hE1]; ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add aH' E1q)) mlm).trans ?_)
        have k := mul_le_mul_of_nonneg_right mq (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
        have n : (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 54 + 1 / 2 ^ 52 ≤ 1 / 2 ^ 50 := by norm_num
        have k2 := mul_le_mul_of_nonneg_left n m0.le
        linarith only [k, k2]
      have a2 : |tx + m| ≤ 1 := by
        rw [abs_of_nonneg (add_nonneg tx0 m0.le)]; linarith only [tx1, mup]
      have a3 : |(tx - m) * (tx + m)| ≤ m * (1 / 2 ^ 50) := by
        rw [abs_mul]; exact (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (mul_le_mul (div_le_div_of_nonneg_right lm (by norm_num)) a3 (abs_nonneg _)
        (by positivity)).trans ?_
      have k := mul_le_mul_of_nonneg_right mup (show (0 : ℝ) ≤ m * (1 / 2 ^ 102) by positivity)
      have e : m / 2 ^ 51 / 2 * (m * (1 / 2 ^ 50)) = m * (m * (1 / 2 ^ 102)) := by ring
      rw [e]
      exact k.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
        (show (42 : ℝ) / 100 * (1 / 2 ^ 102) ≤ 1 / 2 ^ 100 by norm_num) m0.le))
    have t5 : |η / 2 * (1 + tx ^ 2)| ≤ 605 / 1000 * |η| := by
      have s : tx ^ 2 ≤ (43 / 100) ^ 2 := pow_le_pow_left₀ tx0 tx1 2
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + tx ^ 2)]
      have : 1 + tx ^ 2 ≤ 121 / 100 := by linarith only [s]
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
    rw [e]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 aH')) E1m)) t4)) t5) ?_)
    have n : (1 : ℝ) / 2 ^ 99 + 1 / 2 ^ 62 + 2095 / 10000 / 2 ^ 53 + 1 / 2 ^ 100 ≤ 2115 / 10000 / 2 ^ 53 := by
      norm_num
    have k := mul_le_mul_of_nonneg_left n m0.le
    linarith only [k]
  set r := R / m with hr
  have rb : |r| ≤ 2115 / 10000 / 2 ^ 53 + 121 / 100 / 2 ^ 107 / v := by
    have eta : 605 / 1000 * |η| ≤ m * (121 / 100 / 2 ^ 107 / v) := by
      have a1 : 605 / 1000 * |η| ≤ 605 / 1000 * (1 / 2 ^ 107) := mul_le_mul_of_nonneg_left hu (by norm_num)
      have a2 : v / 2 * (121 / 100 / 2 ^ 107 / v) ≤ m * (121 / 100 / 2 ^ 107 / v) :=
        mul_le_mul_of_nonneg_right (hq ▸ mq) (by positivity)
      have e : v / 2 * (121 / 100 / 2 ^ 107 / v) = 605 / 1000 * (1 / 2 ^ 107) := by
        field_simp; ring
      exact a1.trans (e ▸ a2)
    rw [hr, abs_div, abs_of_pos m0, div_le_iff₀ m0, add_mul, mul_comm _ m, mul_comm _ m]
    exact Rb.trans (add_le_add le_rfl eta)
  have eT : Real.tan (u / 2) = m * (1 + (c0 + r)) := by
    rw [hr, hR]; field_simp [m0.ne']; ring
  have ratio : 121 / 100 / 2 ^ 107 / v ≤ 2 / 2 ^ 53 := by
    rw [div_le_iff₀ vpos]
    have := mul_le_mul_of_nonneg_left v0 (show (0 : ℝ) ≤ 2 / 2 ^ 53 by positivity)
    exact le_trans (by norm_num) this
  set y := c0 + r with hy
  have yb : |y| ≤ 1 / 2 ^ 48 := by
    refine (abs_add_le _ _).trans ((add_le_add c0b (rb.trans (add_le_add le_rfl ratio))).trans ?_)
    norm_num
  have yh : |y| ≤ 1 / 2 := yb.trans (by norm_num)
  have y1 : 0 < 1 + y := by
    have := (abs_le.1 yh).1
    linarith only [this]
  have T0 : 0 < Real.tan (u / 2) := by rw [eT]; exact mul_pos m0 y1
  have T2 : Real.tan (u / 2) ≤ 43 / 100 := by
    have a := (abs_le.1 yb).2
    have b := mul_le_mul mup (add_le_add (le_refl (1 : ℝ)) a) y1.le (by norm_num)
    rw [eT]
    exact b.trans (by norm_num)
  have T3 : Real.tan (u / 2) ≤ 2 * m := by
    rw [eT, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ m0.le
    have := (abs_le.1 yh).2
    linarith only [this]
  have lg : |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
    have up := Real.log_le_sub_one_of_pos y1
    have lo := Real.one_sub_inv_le_log_of_pos y1
    have h2 : y - 2 * y ^ 2 ≤ 1 - (1 + y)⁻¹ := by
      have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
      rw [e, le_div_iff₀ y1]
      have : 0 ≤ y ^ 2 * (1 + 2 * y) :=
        mul_nonneg (sq_nonneg _) (by have := (abs_le.1 yh).1; linarith only [this])
      linarith only [this]
    have s := sq_nonneg y
    rw [abs_le]; constructor <;> linarith only [up, lo, h2, s]
  have y2 : 2 * y ^ 2 ≤ 1 / 2 ^ 95 := by
    have : y ^ 2 ≤ (1 / 2 ^ 48) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) yb 2
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  have lt : Real.log (Real.tan (u / 2)) = Real.log m + Real.log (1 + y) := by
    rw [eT, Real.log_mul m0.ne' y1.ne']
  refine ⟨T0, T2, T3, ?_⟩
  have id : Real.log m + c - Real.log (Real.tan (u / 2)) =
      (c - c0) - r - (Real.log (1 + y) - y) := by rw [lt, hy]; ring
  rw [id]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add cc rb)) (lg.trans y2)).trans ?_)
  have n : (1 : ℝ) / 2 ^ 97 + 2115 / 10000 / 2 ^ 53 + 1 / 2 ^ 95 ≤ 2116 / 10000 / 2 ^ 53 := by norm_num
  linarith only [n]

end Mathri.Special.Invgd.F64

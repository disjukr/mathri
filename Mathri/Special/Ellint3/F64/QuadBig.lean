/-
The first quadrant for `ν ≤ -2^200` (`quad_big`): `X(k²/ν)` is negligible, and the error is that of `T`.
-/
module

public import Mathri.Special.Ellint3.F64.QuadReal
public import Mathri.Special.Ellint3.F64.Sum
import Mathri.Special.Real.EllPErr
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Special.Ellint3.F32 (In0)

set_option exponentiation.threshold 2000

variable {ν m r : ℝ} {p q : Pair}

/-- `atan y` against `min(y, 1)`. -/
private theorem atan_ge {y : ℝ} (h : 0 ≤ y) : min y 1 / 2 ≤ Real.arctan y := by
  have M : 0 ≤ min y 1 := le_min h one_pos.le
  refine le_trans ?_ (Real.arctan_mono (min_le_left y 1))
  have t1 : min y 1 ≤ 1 := min_le_right _ _
  generalize min y 1 = t at *
  have c := Real.one_sub_sq_div_two_le_cos (x := t / 2)
  have c1 : 1 / 2 ≤ Real.cos (t / 2) := by nlinarith only [c, M, t1]
  have pi := Real.pi_gt_three
  rw [← Real.arctan_tan (x := t / 2) (by linarith only [M, pi]) (by linarith only [t1, pi])]
  refine Real.arctan_mono ?_
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [c1])]
  have := Real.sin_le (show 0 ≤ t / 2 by linarith only [M])
  have := mul_le_mul_of_nonneg_left c1 M
  linarith

private theorem X_small (h : In0 m r) (hc : 1 / 2 ^ 62 ≤ Real.cos r) {N : ℝ} (N0 : N ≤ 0) : |incX N m r| ≤ -N * Real.sin r ^ 2 * 2 ^ 63 := by
  have hr : r ≤ 2 := h.p1.trans (by linarith only [Real.pi_le_four])
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := -N * Real.sin r ^ 2 * 2 ^ 62)
    (f := fun θ => N * Real.sin θ ^ 2 * ((1 - N * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2))⁻¹) fun θ ht => by
      rw [Set.uIoc_of_le h.p0] at ht
      have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith only [ht.2, h.p1, Real.pi_pos])
      have s1 : Real.sin θ ≤ Real.sin r := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht.1, Real.pi_pos]) h.p1 ht.2
      have s2 := pow_le_pow_left₀ s0 s1 2
      have d1 : 1 / 2 ^ 62 ≤ √(1 - m * Real.sin θ ^ 2) := by
        refine Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (by positivity) hc 2).trans ?_)
        rw [Real.cos_sq']
        linarith only [mul_le_mul_of_nonneg_right h.m1 (sq_nonneg (Real.sin θ)), s2]
      have w1 : 1 ≤ 1 - N * Real.sin θ ^ 2 := by linarith only [mul_nonneg (neg_nonneg.2 N0) (sq_nonneg (Real.sin θ))]
      have pr : 1 / 2 ^ 62 ≤ (1 - N * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2) := d1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) w1)
      have i1 := inv_anti₀ (by positivity) pr
      rw [one_div, inv_inv] at i1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg N0 (sq_nonneg _)), abs_of_pos (inv_pos.2 (lt_of_lt_of_le (by positivity) pr)), ← neg_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left s2 (neg_nonneg.2 N0)) i1 (inv_nonneg.2 (le_trans (by positivity) pr)) (mul_nonneg (neg_nonneg.2 N0) (sq_nonneg _))
  rw [sub_zero, abs_of_nonneg h.p0, Real.norm_eq_abs] at key
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_left hr (show 0 ≤ -N * Real.sin r ^ 2 * 2 ^ 62 from mul_nonneg (mul_nonneg (neg_nonneg.2 N0) (sq_nonneg _)) (by positivity))
  linarith only [this]

private theorem X_T (h : In0 m r) (hn : ν ≤ -2 ^ 200) (hc : 1 / 2 ^ 62 ≤ Real.cos r) (es : √(Real.sin r ^ 2) = Real.sin r) (ec : √(1 - Real.sin r ^ 2) = Real.cos r) :
    |incX (m / ν) m r| ≤ 1 / 2 ^ 20 * (incP ν m r + incX (m / ν) m r) := by
  have a0 : 0 < -ν := lt_of_lt_of_le (by positivity) (le_neg_of_le_neg hn)
  have a1 : (2 : ℝ) ^ 200 ≤ -ν := le_neg_of_le_neg hn
  have N0 : m / ν ≤ 0 := div_nonpos_of_nonneg_of_nonpos h.m0 (by linarith only [a0])
  have Ne : -(m / ν) ≤ 1 / -ν := by rw [← div_neg]; exact div_le_div_of_nonneg_right h.m1 a0.le
  have x := X_small h hc N0
  have s0 := h.S0
  have s1 := Real.sin_le_one r
  rw [← T_atan h (by linarith only [a0]) (by linarith only [a0]) (by linarith only [N0]) es ec, es, ec]
  have N1 : -(m / ν) ≤ 1 := Ne.trans (by rw [div_le_one a0]; exact le_trans (by norm_num) a1)
  have K0 : 1 ≤ (1 - ν) * (1 - m / ν) := by nlinarith only [N0, a0]
  have K1 : (1 - ν) * (1 - m / ν) ≤ 4 * -ν := by
    have b : 1 ≤ -ν := le_trans (by norm_num) a1
    nlinarith only [N0, N1, b, a0]
  have g0 : 1 ≤ √((1 - ν) * (1 - m / ν)) := Real.one_le_sqrt.2 K0
  have g1 := Real.sqrt_le_sqrt K1
  have gsq : √(4 * -ν) * √(4 * -ν) = 4 * -ν := Real.mul_self_sqrt (by linarith only [a0])
  have g2 : (2 : ℝ) ^ 100 ≤ √(4 * -ν) := Real.le_sqrt_of_sq_le (by norm_num at a1 ⊢; linarith only [a1])
  generalize √((1 - ν) * (1 - m / ν)) = g at *
  generalize √(4 * -ν) = G at *
  have D0 : 0 < √(1 - m * Real.sin r ^ 2) := Real.sqrt_pos.2 h.d
  have D1 : √(1 - m * Real.sin r ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith only [mul_nonneg h.m0 (sq_nonneg (Real.sin r))]
  have DC : √(1 - m * Real.sin r ^ 2) * Real.cos r ≤ 1 := (mul_le_of_le_one_left h.C0.le D1).trans (Real.cos_le_one r)
  have y0 : g * Real.sin r ≤ g * Real.sin r / (√(1 - m * Real.sin r ^ 2) * Real.cos r) := by
    rw [le_div_iff₀ (mul_pos D0 h.C0)]; exact mul_le_of_le_one_right (by positivity) DC
  have t := (atan_ge (show 0 ≤ g * Real.sin r by positivity)).trans (Real.arctan_mono y0)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith only [g0])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity))
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) g2
  have x' : |incX (m / ν) m r| * G ≤ Real.sin r ^ 2 / 2 ^ 34 := by
    have i : 1 / -ν = 4 / (G * G) := by rw [gsq]; field_simp
    rw [i] at Ne
    have := mul_le_mul_of_nonneg_right (x.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Ne (sq_nonneg (Real.sin r))) (by positivity))) G0.le
    refine this.trans ?_
    rw [show 4 / (G * G) * Real.sin r ^ 2 * 2 ^ 63 * G = Real.sin r ^ 2 * 2 ^ 65 / G by field_simp; norm_num, div_le_div_iff₀ G0 (by positivity)]
    have z := mul_le_mul_of_nonneg_left g2 (sq_nonneg (Real.sin r))
    have z0 := sq_nonneg (Real.sin r)
    norm_num at z ⊢; linarith only [z, z0]
  have x2 := (mul_le_mul_of_nonneg_left g1 (abs_nonneg (incX (m / ν) m r))).trans x'
  have x3 : |incX (m / ν) m r| * g ≤ Real.sin r / 2 ^ 34 := x2.trans (by
    have : Real.sin r ^ 2 ≤ Real.sin r := by rw [sq]; exact mul_le_of_le_one_left s0.le s1
    linarith only [this])
  have x4 : Real.sin r ≤ min (g * Real.sin r) 1 := le_min (le_mul_of_one_le_left s0.le g0) s1
  norm_num at x3 ⊢; linarith only [x3, x4, s0]

/-- **`ν ≤ -2^200`.** -/
theorem quad_big (h : In0 m r) (hn : ν ≤ -2 ^ 200) (hc : 1 / 2 ^ 62 ≤ Real.cos r) (es : √(Real.sin r ^ 2) = Real.sin r) (ec : √(1 - Real.sin r ^ 2) = Real.cos r)
    (hT : Wp (637 / 10000 * 2 ^ 47) (9 / 8) 317 p (incP ν m r + incX (m / ν) m r))
    (hX : Wp ((2587 / 10000 + 601 / 10000) * 2 ^ 47) (9 / 8) 700 q (incX (m / ν) m r)) (T0 : incP ν m r + incX (m / ν) m r ≠ 0) :
    |val (rAdd p (pNeg q)).1 + val (rAdd p (pNeg q)).2 - incP ν m r| ≤ 1 / 10 / 2 ^ 53 * incP ν m r := by
  have x := X_T h hn hc es ec
  have x0 := abs_nonneg (incX (m / ν) m r)
  have x1 := le_abs_self (incX (m / ν) m r)
  have x2 := neg_abs_le (incX (m / ν) m r)
  have T1 : 0 ≤ incP ν m r + incX (m / ν) m r := by linarith only [x, x0]
  obtain ⟨-, -, e, -⟩ := wp_sum (hT.mono le_rfl le_rfl (by norm_num : 317 ≤ 700)) hX.neg (by norm_num) (by norm_num) (by norm_num) T0
  rw [add_neg_cancel_right, abs_neg, abs_of_nonneg T1] at e
  refine e.trans ?_
  norm_num at x ⊢; linarith only [x, x0, x1, x2, T1]

end Mathri.Special.Ellint3.F64

/-
`Y_a` from below for `2 ≤ a < 6` and tiny `x` (`y_tiny`), by the Wronskian with the order `a - 1`; a crude bound of `Λ` (`lam_big`).
-/
module

public import Mathri.Special.BesselJV.SmallSer
import Mathri.Special.BesselJV.Refl
import Mathri.Special.BesselJV.SmallLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselV

theorem y_tiny {a x mJ bJ : ℝ} (a2 : 2 ≤ a) (a6 : a ≤ 6) (hx : 0 < x) (x1 : x / 2 ≤ 1 / 2 ^ 50) (hj : |(x / 2) ^ (-a) * jV a x| ≤ bJ) (hm : bJ ≤ 2 * mJ)
    (m1 : mJ ≤ 2 ^ 20) (hd : |jD a x| ≤ (x / 2) ^ a * mJ) (hy : |(x / 2) ^ (a - 1) * yV (a - 1) x| ≤ 2 ^ 21) :
    47 / 1000 ≤ mJ * -((x / 2) ^ a * yV a x) := by
  have t0 := half_pos hx
  have T0 := Real.rpow_pos_of_pos t0 a
  have x2 : x ^ 2 / 4 ≤ 137 / 1440 := by
    have := pow_le_pow_left₀ t0.le x1 2
    norm_num at this ⊢; linarith only [this]
  have jp := low_pos (a := a - 1) (by linarith only [a2]) hx x2
  have w := wr_jv (v := a - 1) (by linarith only [a2]) hx
  have r := jV_rec (a - 1) hx
  rw [jD, yD, show a - 1 + 1 = a by ring] at w
  rw [show a - 1 + 1 = a by ring, show a - 1 + 2 = a + 1 by ring] at r
  have r' : x * jV (a - 1) x = a * jV a x + jD a x := by rw [r, jD]; field_simp; ring
  have w' : x * jV (a - 1) x * -yV a x = 2 / Real.pi - x * yV (a - 1) x * jV a x := by linear_combination w
  have Jb : |jV a x| ≤ (x / 2) ^ a * bJ := by
    rw [Real.rpow_neg t0.le, abs_mul, abs_of_pos (inv_pos.2 T0), inv_mul_le_iff₀ T0] at hj; exact hj
  have mb : 0 ≤ bJ := (abs_nonneg _).trans hj
  have a1 : x * jV (a - 1) x ≤ (x / 2) ^ a * (13 * mJ) := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans Jb) (by linarith only [a2] : 0 ≤ a)
    have h2 := (le_abs_self _).trans hd
    have h3 := mul_le_mul a6 (mul_le_mul_of_nonneg_left hm T0.le) (by positivity) (by norm_num)
    rw [r']; linarith only [h1, h2, h3]
  have Te : (x / 2) ^ a = (x / 2) ^ (a - 1) * (x / 2) := by rw [← Real.rpow_add_one t0.ne', sub_add_cancel]
  have a2 : |x * yV (a - 1) x * jV a x| ≤ 1 / 10 ^ 6 := by
    have e1 : |yV (a - 1) x| * (x / 2) ^ a ≤ 2 ^ 21 * (x / 2) := by
      rw [Te, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ t0.le
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos t0 _), mul_comm] at hy; exact hy
    have e2 : |x * yV (a - 1) x * jV a x| ≤ x * (|yV (a - 1) x| * (x / 2) ^ a) * bJ := by
      rw [abs_mul, abs_mul, abs_of_pos hx]
      exact (mul_le_mul_of_nonneg_left Jb (by positivity)).trans (le_of_eq (by ring))
    refine e2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hx.le) mb).trans ?_)
    have e3 := pow_le_pow_left₀ t0.le x1 2
    have e4 := mul_le_mul e3 (hm.trans (by linarith only [m1] : 2 * mJ ≤ 2 ^ 21)) mb (by positivity)
    norm_num at e4 ⊢; linarith only [e4]
  have pi : 636 / 1000 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_lt_d4]
  have lo : 63 / 100 ≤ x * jV (a - 1) x * -yV a x := by rw [w']; linarith only [pi, (abs_le.1 a2).2]
  have xp : 0 < x * jV (a - 1) x := mul_pos hx jp
  have yp : 0 < -yV a x := by
    by_contra h
    have := mul_nonneg xp.le (neg_nonneg.2 (not_lt.1 h))
    linarith only [this, lo]
  have := lo.trans (mul_le_mul_of_nonneg_right a1 yp.le)
  linarith only [this]

theorem lam_big {μ t : ℝ} (t0 : 0 < t) (hμ : |μ| ≤ 1 / 2) (hL : |Real.log t| ≤ 104) : |lam μ t| ≤ 2 ^ 162 := by
  have E : Real.exp 104 ≤ 2 ^ 152 := by
    have l := Real.log_two_gt_d9
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 152), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l]
  by_cases h : μ = 0
  · rw [lam, phi, h, neg_zero, ite_eq_left rfl, abs_mul, abs_neg]; norm_num; linarith only [hL]
  · have e : lam μ t = -((Real.exp (-(2 * μ * Real.log t)) - 1) / μ) := by
      rw [lam, phi, ite_eq_right (neg_ne_zero.2 h), Real.rpow_def_of_pos t0, show Real.log t * (2 * -μ) = -(2 * μ * Real.log t) by ring]; field_simp; ring
    have m := abs_pos.2 h
    rw [e, abs_neg, abs_div, div_le_iff₀ m]
    set z := -(2 * μ * Real.log t) with hz
    have z1 : |z| ≤ 208 * |μ| := by
      rw [hz, abs_neg, abs_mul, abs_mul, abs_two]; linarith only [mul_le_mul_of_nonneg_left hL m.le]
    have z2 : |z| ≤ 104 := z1.trans (by linarith only [hμ])
    have k : |Real.exp z - 1| ≤ |z| * Real.exp 104 := by
      have p := Real.exp_pos z
      have mo : Real.exp z ≤ Real.exp 104 := Real.exp_le_exp.2 ((le_abs_self _).trans z2)
      have o : 1 ≤ Real.exp (104 : ℝ) := Real.one_le_exp (by norm_num)
      have b := Real.add_one_le_exp z
      rcases le_total 0 z with c | c
      · have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) p.le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at a
        rw [abs_of_nonneg c, abs_of_nonneg (by linarith only [b, c])]
        linarith only [a, mul_le_mul_of_nonneg_left mo c]
      · rw [abs_of_nonpos c, abs_of_nonpos (by linarith only [Real.exp_le_one_iff.2 c])]
        linarith only [b, mul_le_mul_of_nonneg_left o (neg_nonneg.2 c)]
    refine (k.trans (mul_le_mul z1 E (by positivity) (by positivity))).trans ?_
    rw [mul_assoc, mul_comm |μ|, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) m.le

end Mathri.Special.BesselJV

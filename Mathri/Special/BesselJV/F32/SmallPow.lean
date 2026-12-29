/-
`smP`, the power `(x/2)^a` for `0 ≤ a < 6`: near `e^(a·L)`, `L = log(x/2)`, or tiny (`pw_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.FnRest
import Mathri.Special.BesselV.F32.EmSpec
import Mathri.Special.BesselV.F32.ExSpec
import Mathri.Special.BesselV.F32.ClSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselV.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

theorem pw_ok (fma : Bool) {a l : Binary64} (fa : Fin64 a) (fl : Fin64 l) (a0 : 0 ≤ val a) (a6 : val a ≤ 6) {L : ℝ} (L0 : |L| ≤ 104) (L1 : L ≤ 21 / 10)
    (hl : |val l - L| ≤ (23 / 20 + 1001 / 1000 * |L|) / 2 ^ 53) :
    Fin64 (exV fma (clF (a * l))) ∧ ((-299 ≤ val a * L ∧ |val (exV fma (clF (a * l))) - Real.exp (val a * L)| ≤ 125 / 10 ^ 15 * Real.exp (val a * L)) ∨
      (val a * L ≤ -299 ∧ 1 / 2 ^ 434 ≤ val (exV fma (clF (a * l))) ∧ val (exV fma (clF (a * l))) ≤ 1 / 2 ^ 429)) := by
  have m1 : |val a * (val l - L)| ≤ val a * ((23 / 20 + 1001 / 1000 * |L|) / 2 ^ 53) := by
    rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left hl a0
  have aL : |val a * L| ≤ 624 := by rw [abs_mul, abs_of_nonneg a0]; exact (mul_le_mul a6 L0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have m2 : val a * |L| = |val a * L| := by rw [abs_mul, abs_of_nonneg a0]
  have d1 : |val a * val l - val a * L| ≤ (69 / 10 + 1001 / 1000 * |val a * L|) / 2 ^ 53 := by
    rw [← mul_sub]; refine m1.trans ?_
    rw [← mul_div_assoc, mul_add]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [a6, m2]
  have s1 : |val a * val l| ≤ |val a * L| + 1 := by
    have := abs_sub_abs_le_abs_sub (val a * val l) (val a * L)
    norm_num [-abs_mul] at d1; linarith only [this, d1, aL]
  obtain ⟨f1, e1⟩ := mulA fa fl ((by linarith only [s1, aL] : |val a * val l| ≤ 2 ^ 10).trans' (le_refl _) |>.trans (p2_le (by norm_num)))
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have d2 : |val (a * l) - val a * L| ≤ (8 + 2002 / 1000 * |val a * L|) / 2 ^ 53 := by
    have := abs_sub_le (val (a * l)) (val a * val l) (val a * L)
    have e1 := e1.trans (add_le_add_right i10 _)
    norm_num [-abs_mul] at d1 e1 ⊢; linarith only [this, d1, e1, s1, abs_nonneg (val a * L)]
  obtain ⟨f2, v2⟩ := clF_ok f1
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have cl : |val (clF (a * l))| ≤ 300 := by
    rw [v2, abs_le]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩
  obtain ⟨f3, e3⟩ := exV_ok fma f2 (cl.trans (by norm_num))
  refine ⟨f3, ?_⟩
  have aLu : val a * L ≤ 126 / 10 := by
    rcases le_total 0 L with h | h
    · exact (mul_le_mul a6 L1 h (by norm_num)).trans (by norm_num)
    · linarith only [mul_nonpos_of_nonneg_of_nonpos a0 h]
  have d3 : |val (a * l) - val a * L| ≤ 1 / 2 ^ 40 := d2.trans (by norm_num [-abs_mul]; linarith only [aL])
  obtain ⟨d4, d5⟩ := abs_le.1 d3
  rcases le_total (-299) (val a * L) with h | h
  · left
    refine ⟨h, ?_⟩
    have v3 : val (clF (a * l)) = val (a * l) := by
      rw [v2, min_eq_left (by norm_num at d5; linarith only [d5, aLu]), max_eq_left (by norm_num at d4; linarith only [d4, h])]
    rw [v3] at e3
    have aL2 : |val a * L| ≤ 299 := abs_le.2 ⟨h, by linarith only [aLu]⟩
    have d6 : |val (a * l) - val a * L| ≤ 674 / 10 ^ 16 := d2.trans (by norm_num [-abs_mul]; linarith only [aL2])
    have p := Real.exp_pos (val a * L)
    have E : |Real.exp (val (a * l)) - Real.exp (val a * L)| ≤ 675 / 10 ^ 16 * Real.exp (val a * L) := by
      rw [show Real.exp (val (a * l)) - Real.exp (val a * L) = (Real.exp (val (a * l) - val a * L) - 1) * Real.exp (val a * L) by
        rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul], abs_mul, abs_of_pos p]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      have q := Real.abs_exp_sub_one_sub_id_le (d6.trans (by norm_num))
      have q2 := pow_le_pow_left₀ (abs_nonneg _) d6 2
      rw [sq_abs] at q2
      have := abs_sub_abs_le_abs_sub (Real.exp (val (a * l) - val a * L) - 1) (val (a * l) - val a * L)
      norm_num at q2 d6 ⊢; linarith only [q, q2, this, d6]
    have t := abs_sub_le (val (exV fma (clF (a * l)))) (Real.exp (val (a * l))) (Real.exp (val a * L))
    have u := (abs_le.1 E).2
    norm_num at e3 u E ⊢; linarith only [t, e3, u, E, p]
  · right
    refine ⟨h, ?_, ?_⟩
    · have : 1 / 2 ^ 433 ≤ Real.exp (val (clF (a * l))) := by
        refine le_trans ?_ (Real.exp_le_exp.2 (abs_le.1 cl).1)
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 433), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l2]
      have w : (1 : ℝ) / 2 ^ 433 = 2 * (1 / 2 ^ 434) := by rw [pow_succ (2 : ℝ) 433]; field_simp
      have w0 : (0 : ℝ) < 1 / 2 ^ 434 := by positivity
      rw [w] at this
      generalize (1 : ℝ) / 2 ^ 434 = z at *
      have := (abs_le.1 e3).1
      norm_num at this; linarith only [this, ‹2 * z ≤ _›, w0]
    · have : Real.exp (val (clF (a * l))) ≤ 1 / 2 ^ 430 := by
        have b : val (clF (a * l)) ≤ -(2989 / 10) := by
          rw [v2]; exact max_le ((min_le_left _ _).trans (by norm_num at d5; linarith only [d5, h])) (by norm_num)
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 430), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [b, l2']
      have w : (1 : ℝ) / 2 ^ 429 = 2 * (1 / 2 ^ 430) := by rw [pow_succ (2 : ℝ) 429]; field_simp
      have w0 : (0 : ℝ) < 1 / 2 ^ 430 := by positivity
      rw [w]
      generalize (1 : ℝ) / 2 ^ 430 = z at *
      have := (abs_le.1 e3).2
      norm_num at this; linarith only [this, ‹_ ≤ z›, w0]

end Mathri.Special.BesselJV.F32

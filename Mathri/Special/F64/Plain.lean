/-
Single operations of doubles on approximations, with absolute errors: `x` within `ex` of `X`, `|X| ≤ A`, and so on. The
underflow term is `2^-1000`.
-/
module

public import Mathri.Special.F64.Dq
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {x y z : Binary64} {X Y Z A B ex ey ez : ℝ}

/-- The size of an approximation. -/
theorem near_abs (h : |val x - X| ≤ ex) (hA : |X| ≤ A) : |val x| ≤ A + ex := by
  have := abs_sub_abs_le_abs_sub (val x) X; linarith only [this, h, hA]

/-- The error of a product of approximations. -/
theorem prod_err {x y : ℝ} (hx : |x - X| ≤ ex) (hy : |y - Y| ≤ ey) (hA : |X| ≤ A) (hB : |Y| ≤ B) : |x * y - X * Y| ≤ A * ey + B * ex + ex * ey := by
  have e0 := (abs_nonneg _).trans hx
  have e1 := (abs_nonneg _).trans hy
  have A0 := (abs_nonneg _).trans hA
  have B0 := (abs_nonneg _).trans hB
  rw [show x * y - X * Y = X * (y - Y) + Y * (x - X) + (x - X) * (y - Y) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have i1 := mul_le_mul hA hy (abs_nonneg _) A0
  have i2 := mul_le_mul hB hx (abs_nonneg _) B0
  have i3 := mul_le_mul hx hy (abs_nonneg _) e0
  linarith only [i1, i2, i3]

theorem mulN (fx : Fin64 x) (fy : Fin64 y) (hx : |val x - X| ≤ ex) (hy : |val y - Y| ≤ ey) (hA : |X| ≤ A) (hB : |Y| ≤ B)
    (h : (A + ex) * (B + ey) ≤ 2 ^ 1000) :
    Fin64 (x * y) ∧ |val (x * y) - X * Y| ≤ A * ey + B * ex + ex * ey + 1 / 2 ^ 53 * ((A + ex) * (B + ey)) + 1 / 2 ^ 1000 := by
  have a := near_abs hx hA
  have b := near_abs hy hB
  have p : |val x * val y| ≤ (A + ex) * (B + ey) := by rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  obtain ⟨f, -, e⟩ := op_mul fx fy (p.trans h)
  refine ⟨f, ?_⟩
  have q := prod_err hx hy hA hB
  have := abs_add_le (val (x * y) - val x * val y) (val x * val y - X * Y)
  rw [sub_add_sub_cancel] at this
  linarith only [this, q, e, p]

theorem addN (fx : Fin64 x) (fy : Fin64 y) (hx : |val x - X| ≤ ex) (hy : |val y - Y| ≤ ey) (hA : |X + Y| ≤ A) (h : A + ex + ey ≤ 2 ^ 1000) :
    Fin64 (x + y) ∧ |val (x + y) - (X + Y)| ≤ ex + ey + 1 / 2 ^ 53 * (A + ex + ey) + 1 / 2 ^ 1000 := by
  have q : |val x + val y - (X + Y)| ≤ ex + ey := by
    rw [show val x + val y - (X + Y) = (val x - X) + (val y - Y) by ring]; exact (abs_add_le _ _).trans (add_le_add hx hy)
  have p : |val x + val y| ≤ A + ex + ey := by
    have := abs_sub_abs_le_abs_sub (val x + val y) (X + Y); linarith only [this, q, hA]
  obtain ⟨f, -, e⟩ := op_add fx fy (p.trans h)
  refine ⟨f, ?_⟩
  have := abs_add_le (val (x + y) - (val x + val y)) (val x + val y - (X + Y))
  rw [sub_add_sub_cancel] at this
  linarith only [this, q, e, p]

theorem subN (fx : Fin64 x) (fy : Fin64 y) (hx : |val x - X| ≤ ex) (hy : |val y - Y| ≤ ey) (hA : |X - Y| ≤ A) (h : A + ex + ey ≤ 2 ^ 1000) :
    Fin64 (x - y) ∧ |val (x - y) - (X - Y)| ≤ ex + ey + 1 / 2 ^ 53 * (A + ex + ey) + 1 / 2 ^ 1000 := by
  have q : |val x - val y - (X - Y)| ≤ ex + ey := by
    rw [show val x - val y - (X - Y) = (val x - X) - (val y - Y) by ring]; exact (abs_sub _ _).trans (add_le_add hx hy)
  have p : |val x - val y| ≤ A + ex + ey := by
    have := abs_sub_abs_le_abs_sub (val x - val y) (X - Y); linarith only [this, q, hA]
  obtain ⟨f, -, e⟩ := op_sub fx fy (p.trans h)
  refine ⟨f, ?_⟩
  have := abs_add_le (val (x - y) - (val x - val y)) (val x - val y - (X - Y))
  rw [sub_add_sub_cancel] at this
  linarith only [this, q, e, p]

/-- `x·y + z`. -/
theorem fmN (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (hx : |val x - X| ≤ ex) (hy : |val y - Y| ≤ ey) (hz : |val z - Z| ≤ ez)
    (hA : |X| ≤ A) (hB : |Y| ≤ B) {M : ℝ} (h1 : (A + ex) * (B + ey) ≤ M) (h2 : |Z| + ez ≤ M) (hM : M ≤ 2 ^ 100) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (X * Y + Z)| ≤ A * ey + B * ex + ex * ey + ez + 4 / 2 ^ 53 * M + 4 / 2 ^ 1000 := by
  have a := near_abs hx hA
  have c := near_abs hy hB
  have p : |val x * val y| ≤ (A + ex) * (B + ey) := by rw [abs_mul]; exact mul_le_mul a c (abs_nonneg _) ((abs_nonneg _).trans a)
  obtain ⟨f, e⟩ := pFm_spec b fx fy fz (p.trans h1) ((near_abs hz le_rfl).trans h2) hM
  refine ⟨f, ?_⟩
  have q := prod_err hx hy hA hB
  have := abs_add_three (val (pFm b x y z) - (val x * val y + val z)) (val x * val y - X * Y) (val z - Z)
  rw [show val (pFm b x y z) - (val x * val y + val z) + (val x * val y - X * Y) + (val z - Z) = val (pFm b x y z) - (X * Y + Z) by ring] at this
  linarith only [this, q, e, hz]

/-- A quotient by a positive approximation. -/
theorem divN {D η Q : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x - X| ≤ ex) (hD : D ≤ Y) (D0 : 0 < D) (hy : |val y - Y| ≤ η * Y)
    (h0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 20) (hQ : |X / Y| ≤ Q) (h : Q + ex / D ≤ 2 ^ 900) :
    Fin64 (x / y) ∧ |val (x / y) - X / Y| ≤ (1 + 1 / 2 ^ 18) * (ex / D + Q * (η + 1 / 2 ^ 53)) + 1 / 2 ^ 1000 := by
  have Y0 := D0.trans_le hD
  have e0 := (abs_nonneg _).trans hx
  have Q0 := (abs_nonneg _).trans hQ
  have a := abs_le.1 hy
  have ηY := mul_le_mul_of_nonneg_right hη Y0.le
  have y0 : 0 < val y := by linarith only [a.1, ηY, Y0]
  have y1 : Y ≤ (1 + 1 / 2 ^ 19) * val y := by linarith only [a.1, ηY, Y0]
  have m1 : 0 ≤ ex / D := by positivity
  have q : |val x / val y - X / Y| ≤ (1 + 1 / 2 ^ 19) * (ex / D + Q * η) := by
    rw [show val x / val y - X / Y = ((val x - X) - X / Y * (val y - Y)) / val y by field_simp; ring, abs_div, abs_of_pos y0, div_le_iff₀ y0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have i1 := mul_le_mul hQ hy (abs_nonneg _) Q0
    have i2 : ex ≤ ex / D * Y := by rw [div_mul_eq_mul_div, le_div_iff₀ D0]; exact mul_le_mul_of_nonneg_left hD e0
    have i3 := mul_le_mul_of_nonneg_left y1 (show 0 ≤ ex / D + Q * η by positivity)
    linarith only [i1, i2, i3, hx]
  have p := abs_sub_abs_le_abs_sub (val x / val y) (X / Y)
  have qη : Q * η ≤ Q * (1 / 2 ^ 20) := mul_le_mul_of_nonneg_left hη Q0
  have big : (2 : ℝ) ^ 900 * 4 ≤ 2 ^ 1000 := by norm_num
  have w : |val x / val y| ≤ (1 + 1 / 2 ^ 18) * (Q + ex / D) := by linarith only [p, q, hQ, qη, m1, Q0]
  have fq := div_fin fx fy y0.ne' (by
    refine w.trans ?_
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1000 * 2 ^ 23 := by norm_num
    rw [this]; linarith only [h, big, m1, Q0, (by positivity : (0 : ℝ) < 2 ^ 1000), (by norm_num : (2 : ℝ) ^ 1000 ≤ 2 ^ 1000 * 2 ^ 23)])
  refine ⟨fq, ?_⟩
  have e := rerr (val x / val y)
  rw [← div_val fy fq] at e
  have := abs_add_le (val (x / y) - val x / val y) (val x / val y - X / Y)
  rw [sub_add_sub_cancel] at this
  linarith only [this, q, e, w, m1, Q0, (by positivity : 0 ≤ Q * η)]

/-- A square root of a positive approximation. -/
theorem sqrtN {η : ℝ} (fx : Fin64 x) (hx : |val x - X| ≤ η * X) (h0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 20) (hX : 1 / 2 ^ 600 ≤ X) :
    Fin64 (ExecFloat.Binary.sqrt x) ∧ |val (ExecFloat.Binary.sqrt x) - √X| ≤ ((1 / 2 + 1 / 2 ^ 18) * η + 9 / 8 / 2 ^ 53) * √X := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have R0 := Real.sqrt_pos.2 X0
  have RR := Real.mul_self_sqrt X0.le
  have a := abs_le.1 hx
  have ηX := mul_le_mul_of_nonneg_right hη X0.le
  have x0 : 0 < val x := by linarith only [a.1, ηX, X0]
  have r0 := Real.sqrt_pos.2 x0
  have rr := Real.mul_self_sqrt x0.le
  have r1 : (1 - 1 / 2 ^ 19) * √X ≤ √(val x) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq √X, RR]
    linarith only [a.1, ηX, X0, mul_le_mul_of_nonneg_right (by norm_num : (1 - 1 / 2 ^ 19 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 20) X0.le]
  have q : |√(val x) - √X| ≤ (1 / 2 + 1 / 2 ^ 19) * η * √X := by
    have e : (√(val x) - √X) * (√(val x) + √X) = val x - X := by linear_combination rr - RR
    have e' := congrArg abs e
    rw [abs_mul, abs_of_pos (add_pos r0 R0)] at e'
    have k := mul_le_mul_of_nonneg_left (show (2 - 1 / 2 ^ 19) * √X ≤ √(val x) + √X by linarith only [r1]) (abs_nonneg (√(val x) - √X))
    have t := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ (1 / 2 + 1 / 2 ^ 19) * (2 - 1 / 2 ^ 19)) (show 0 ≤ η * (√X * √X) by positivity)
    have : |√(val x) - √X| * ((2 - 1 / 2 ^ 19) * √X) ≤ (1 / 2 + 1 / 2 ^ 19) * η * √X * ((2 - 1 / 2 ^ 19) * √X) := by
      have hx' : |val x - X| ≤ η * (√X * √X) := by rw [RR]; exact hx
      linarith only [k, e', hx', t]
    exact le_of_mul_le_mul_right this (mul_pos (by norm_num) R0)
  have f := sqrt_fin fx x0.le
  refine ⟨f, ?_⟩
  have e := rerr √(val x)
  rw [← sqrt_val fx x0.le, abs_of_pos r0] at e
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * √X := by
    have : (1 : ℝ) / 2 ^ 300 ≤ √X := Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by norm_num)) hX)
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * (1 / 2 ^ 300))]
  have := abs_add_le (val (ExecFloat.Binary.sqrt x) - √(val x)) (√(val x) - √X)
  rw [sub_add_sub_cancel] at this
  have q' := abs_le.1 q
  have ηR := mul_le_mul_of_nonneg_right hη R0.le
  linarith only [this, q, q'.2, e, t, R0, ηR, mul_nonneg h0 R0.le]

end Mathri.Special.F64

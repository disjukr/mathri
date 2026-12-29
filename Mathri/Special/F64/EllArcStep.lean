/-
Fast2Sum in any order, and `2·arctan` of a sum with a small second term.
-/
module

public import Mathri.Special.F64.EllFastT
public import Mathri.Special.F64.DqS
public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.EllPoly
public import Mathri.Special.Real.EllGaussAng
import Mathri.F64.Exact
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real _root_.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {s c a U C K : ℝ}

/-- Fast2Sum in any order. -/
theorem f2_any {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 64) (hy : |val y| ≤ 64) :
    Fin64 (pF2 x y).1 ∧ Fin64 (pF2 x y).2 ∧ |val (pF2 x y).1 - (val x + val y)| ≤ 1 / 2 ^ 53 * |val x + val y| + 1 / 2 ^ 1000 ∧
      (|val y| ≤ |val x| → val (pF2 x y).1 + val (pF2 x y).2 = val x + val y) ∧
      (|val x| ≤ |val y| → |val (pF2 x y).1 + val (pF2 x y).2 - (val x + val y)| ≤ 11 / 2 ^ 53 * |val y| + 4 / 2 ^ 1000) := by
  have big : (1024 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have x0 := abs_nonneg (val x); have y0 := abs_nonneg (val y)
  have a := abs_le.1 (le_refl |val x|)
  have c := abs_le.1 (le_refl |val y|)
  have s0 : |val x + val y| ≤ |val x| + |val y| := abs_add_le _ _
  obtain ⟨f1, -, e1⟩ := op_add fx fy (by linarith only [s0, hx, hy, big])
  have b1 := abs_le.1 e1
  have s1 : |val (x + y) - val x| ≤ |val y| + 1 / 2 ^ 53 * (|val x| + |val y|) + 1 / 2 ^ 1000 := by
    rw [abs_le]; constructor <;> linarith only [b1.1, b1.2, s0, c.1, c.2]
  obtain ⟨f2, -, e2⟩ := op_sub f1 fx (by linarith only [s1, hx, hy, big, t1])
  have b2 := abs_le.1 e2
  have bs := abs_le.1 s1
  have s2 : |val y - val (x + y - x)| ≤ 3 * (|val y| + |val x|) + 3 / 2 ^ 1000 := by
    rw [abs_le]; constructor <;> linarith only [b2.1, b2.2, bs.1, bs.2, s1, c.1, c.2, x0, y0, t0]
  obtain ⟨f3, -, e3⟩ := op_sub fy f2 (by linarith only [s2, hx, hy, big, t1])
  have b3 := abs_le.1 e3
  refine ⟨f1, f3, e1, fun h => ?_, fun h => ?_⟩
  · exact (ddl_f2s fx fy (by linarith only [hx, (by norm_num : (64 : ℝ) ≤ 2 ^ 60)]) (.inl h)).2.2.2.1
  · change |val (x + y) + val (y - (x + y - x)) - _| ≤ _
    rw [abs_le]; constructor <;> linarith only [b3.1, b3.2, b2.1, b2.2, s1, s2, h, y0, t0]

/-- `arctan` next to `h`. -/
theorem arctan_step {h x : ℝ} (h1 : |h| ≤ 126 / 1000) (x1 : |x| ≤ 1 / 2 ^ 40) :
    |arctan (h + x) - arctan h - x * (1 - h ^ 2)| ≤ |x| * (26 / 100000 + 2 * |x|) := by
  have x0 := abs_nonneg x
  have h2 : h ^ 2 ≤ 15876 / 1000000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg h) h1 2).trans (by norm_num)
  have h20 := sq_nonneg h
  have hx : |h * x| ≤ 126 / 1000 * |x| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 x0
  have hx' := abs_le.1 hx
  have D0 : 99 / 100 ≤ 1 + (h + x) * h := by linarith only [hx'.1, h20, x1]
  have e := arctan_sub_eq (q := h + x) (t := h) (by linarith only [D0])
  rw [add_sub_cancel_left] at e
  rw [e]
  set y := x / (1 + (h + x) * h) with hy
  have Dp : 0 < 1 + (h + x) * h := by linarith only [D0]
  have ay : |y| ≤ 102 / 100 * |x| := by
    rw [hy, abs_div, abs_of_pos Dp, div_le_iff₀ Dp]
    have := mul_le_mul_of_nonneg_left D0 x0; linarith only [this, x0]
  have c := arctan_sub_le (t := y) (lt_of_le_of_lt ay (by linarith only [x1, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1024)]))
  have c3 : |y| ^ 3 / 2 ≤ |x| * |x| / 2 := by
    have := pow_le_pow_left₀ (abs_nonneg y) ay 3
    have k : |x| * (|x| * |x|) ≤ 1 / 2 ^ 40 * (|x| * |x|) := mul_le_mul_of_nonneg_right x1 (by positivity)
    have k0 : 0 ≤ |x| * |x| := by positivity
    linarith only [this, k, k0]
  have d : |y - x * (1 - h ^ 2)| ≤ |x| * (256 / 1000000 + 13 / 100 * |x|) := by
    have id : y - x * (1 - h ^ 2) = x * (h ^ 2 * h ^ 2 - h * x * (1 - h ^ 2)) / (1 + (h + x) * h) := by
      rw [eq_div_iff Dp.ne', sub_mul, hy, div_mul_cancel₀ _ Dp.ne']; ring
    rw [id, abs_div, abs_of_pos Dp, abs_mul, div_le_iff₀ Dp, mul_assoc |x| (_ + _)]
    refine mul_le_mul_of_nonneg_left ?_ x0
    have k1 : h ^ 2 * h ^ 2 ≤ 253 / 1000000 := (mul_le_mul h2 h2 h20 (by norm_num)).trans (by norm_num)
    have k2 : |h * x * (1 - h ^ 2)| ≤ 126 / 1000 * |x| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [h2] : 0 ≤ 1 - h ^ 2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [h20])).trans hx
    have := abs_sub (h ^ 2 * h ^ 2) (h * x * (1 - h ^ 2))
    rw [abs_of_nonneg (by positivity : 0 ≤ h ^ 2 * h ^ 2)] at this
    have k3 := mul_le_mul_of_nonneg_left D0 (show 0 ≤ 256 / 1000000 + 13 / 100 * |x| by positivity)
    linarith only [this, k1, k2, k3, x0]
  have := abs_add_le (arctan y - y) (y - x * (1 - h ^ 2))
  rw [sub_add_sub_cancel] at this
  linarith only [this, c, c3, d, x0, mul_nonneg x0 x0]

end Mathri.Special.F64

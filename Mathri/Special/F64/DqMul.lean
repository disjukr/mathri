/-
The product of two pairs of `Mathri.Special.F64.Dq`.
-/
module

public import Mathri.Special.F64.DqPr
public import Mathri.Special.F64.PairSum
public import Mathri.F64.Dd.F2s
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- **The product.** -/
theorem Pr.mul (b : Bool) (hp : Pr k n p X) (hq : Pr j m q Y) (k0 : 0 ≤ k) (j0 : 0 ≤ j) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40)
    (hn : n + m ≤ 190) (hXY : X * Y ≤ 32) : Prn (k + j + 32) (n + m) (pMul b p q) (X * Y) := by
  have X0 := hp.pos
  have Y0 := hq.pos
  have Z0 : 0 < X * Y := mul_pos X0 Y0
  have hk' : k ≤ 2 ^ 50 := hk.trans (by norm_num)
  have hj' : j ≤ 2 ^ 50 := hj.trans (by norm_num)
  obtain ⟨x0, x1, x2⟩ := hp.head_bounds hk'
  obtain ⟨y0, y1, y2⟩ := hq.head_bounds hj'
  have lo : 1 / 2 ^ (n + m) ≤ X * Y := by
    rw [show (1 : ℝ) / 2 ^ (n + m) = 1 / 2 ^ n * (1 / 2 ^ m) by rw [pow_add]; field_simp]
    exact mul_le_mul hp.lo hq.lo (by positivity) X0.le
  have tiny : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 105 * (X * Y) := by
    have : (1 : ℝ) / 2 ^ 190 ≤ X * Y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) lo
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 190))]
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have xy1 : val p.1 * val q.1 ≤ (1 + 1 / 2 ^ 45) * (X * Y) := by
    refine (mul_le_mul x1 y1 y0.le (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 47) * X * ((1 + 1 / 2 ^ 47) * Y) = (1 + 1 / 2 ^ 47) * (1 + 1 / 2 ^ 47) * (X * Y) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
  have xy0 : 0 < val p.1 * val q.1 := mul_pos x0 y0
  have big : (2 : ℝ) ^ 11 = 2048 := by norm_num
  obtain ⟨f1, f2, e1, e2⟩ := mulE_near b hp.fh hq.fh (by rw [abs_of_pos x0]; linarith only [x1, hp.hi, X0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
    (by rw [abs_of_pos y0]; linarith only [y1, hq.hi, Y0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
    (by rw [abs_of_pos xy0]; linarith only [xy1, hXY, big, Z0])
  rw [abs_of_pos xy0] at e1 e2
  -- the cross terms
  have c1 : |val p.1 * val q.2| ≤ 17 / 16 / 2 ^ 48 * (X * Y) := by
    rw [abs_mul, abs_of_pos x0]
    refine (mul_le_mul x1 hq.ln (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 47) * X * (1 / 2 ^ 48 * Y) = (1 + 1 / 2 ^ 47) * (1 / 2 ^ 48) * (X * Y) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
  have c2 : |val p.2 * val q.1| ≤ 17 / 16 / 2 ^ 48 * (X * Y) := by
    rw [abs_mul, abs_of_pos y0]
    refine (mul_le_mul hp.ln y1 y0.le (by positivity)).trans ?_
    rw [show 1 / 2 ^ 48 * X * ((1 + 1 / 2 ^ 47) * Y) = (1 + 1 / 2 ^ 47) * (1 / 2 ^ 48) * (X * Y) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
  have c3 : |val p.2 * val q.2| ≤ 1 / 2 ^ 96 * (X * Y) := by
    rw [abs_mul]
    refine (mul_le_mul hp.ln hq.ln (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨f3, -, e3⟩ := op_mul hp.fl hq.fh (c2.trans (by linarith only [hXY, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)]))
  have c2' : |val (p.2 * q.1)| ≤ 9 / 8 / 2 ^ 48 * (X * Y) := by
    have := abs_sub_abs_le_abs_sub (val (p.2 * q.1)) (val p.2 * val q.1)
    linarith only [this, e3, c2, tiny, t2, Z0]
  obtain ⟨f4, e4⟩ := pFm_spec b hp.fh hq.fl f3 (M := 9 / 8 / 2 ^ 48 * (X * Y)) (by linarith only [c1, Z0]) c2'
    (by linarith only [hXY, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  set P := val (p.1 * q.1)
  set E := val (mulE b p.1 q.1 (p.1 * q.1))
  set G := val (pFm b p.1 q.2 (p.2 * q.1))
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 e3
  have a4 := abs_le.1 e4
  have d1 := abs_le.1 c1
  have d2 := abs_le.1 c2
  have d3 := abs_le.1 c3
  have eg : |E + G| ≤ 5 / 2 / 2 ^ 48 * (X * Y) := by
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, d1.1, d1.2, d2.1, d2.2, c2, xy1, tiny, t2, Z0]
  obtain ⟨f5, -, e5⟩ := op_add f2 f4 (eg.trans (by linarith only [hXY, Z0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)]))
  have a5 := abs_le.1 e5
  set L := val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1))
  -- the pairs' own errors
  have ep : |(val p.1 + val p.2) * (val q.1 + val q.2) - X * Y| ≤ (k + j + 1) / 2 ^ 100 * (X * Y) := by
    have h1 := hp.err
    have h2 := hq.err
    set x := val p.1 + val p.2
    set y := val q.1 + val q.2
    rw [show x * y - X * Y = (x - X) * (y - Y) + X * (y - Y) + Y * (x - X) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos X0, abs_of_pos Y0]
    have i1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have i2 := mul_le_mul_of_nonneg_left h2 X0.le
    have i3 := mul_le_mul_of_nonneg_left h1 Y0.le
    have i4 : k * j ≤ 2 ^ 40 * 2 ^ 40 := mul_le_mul hk hj j0 (by positivity)
    have i5 := mul_le_mul_of_nonneg_right i4 Z0.le
    have i6 : k / 2 ^ 100 * X * (j / 2 ^ 100 * Y) = 1 / 2 ^ 200 * (k * j * (X * Y)) := by ring
    rw [i6] at i1
    linarith only [i1, i2, i3, i5, Z0]
  have a6 := abs_le.1 ep
  refine pr_f2 (k := k + j + 32) f1 f5 lo hXY ?_ ?_ ?_ (by linarith only [hk, hj, (by norm_num : (2 : ℝ) ^ 40 * 2 + 32 ≤ 2 ^ 50)])
    (hn.trans (by norm_num))
  · have x3 : (1 - 1 / 2 ^ 45) * (X * Y) ≤ val p.1 * val q.1 := by
      refine le_trans ?_ (mul_le_mul x2 y2 (mul_nonneg (by norm_num) Y0.le) x0.le)
      rw [show (1 - 1 / 2 ^ 47) * X * ((1 - 1 / 2 ^ 47) * Y) = (1 - 1 / 2 ^ 47) * (1 - 1 / 2 ^ 47) * (X * Y) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) Z0.le
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, x3, xy1, tiny, t2, Z0]
  · have := abs_sub_abs_le_abs_sub L (E + G)
    linarith only [this, e5, eg, tiny, t2, Z0]
  · have w : (val p.1 + val p.2) * (val q.1 + val q.2) = val p.1 * val q.1 + val p.1 * val q.2 + val p.2 * val q.1 + val p.2 * val q.2 := by ring
    rw [w] at a6
    have kk : (k + j + 32) / 2 ^ 100 * (X * Y) = (k + j + 1) / 2 ^ 100 * (X * Y) + 31 / 2 ^ 100 * (X * Y) := by ring
    rw [kk]
    rw [abs_le]
    constructor <;> linarith only [a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, d3.1, d3.2, d2.1, d2.2, c2, xy1, tiny, t2, Z0, eg]

end Mathri.Special.F64

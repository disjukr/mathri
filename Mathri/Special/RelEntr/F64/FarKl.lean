/-
`kl_div` away from `x = y` (`far_kl'`): the parts `P` and `t` of `rel_entr` (`far_core`) less `x - y`, by two
exact sums. The function may be 65 times smaller than `x·|log(x/y)|`.
-/
module

public import Mathri.Special.RelEntr.F64.Near
import Mathri.Special.RelEntr.F64.Far
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`kl_div` away from `x = y`.** -/
theorem far_kl' (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hX1 : 1 / 2 ^ 480 ≤ val x) (hX2 : val x ≤ 2 ^ 480) (hY1 : 1 / 2 ^ 480 ≤ val y) (hY2 : val y ≤ 2 ^ 480)
    (hr1 : 1 / 2 ^ 480 ≤ val x / val y) (hr2 : val x / val y ≤ 2 ^ 480) (hd : val x ≤ 32 * |val x - val y|) :
    Good (farK true b W x y) (F true (val x) (val y)) ∧ 1 / 2 ^ 500 ≤ |F true (val x) (val y)| := by
  obtain ⟨fP, ft, G1, G2, bP, bt, e⟩ := far_core b hI fx fy hX1 hX2 hY1 hY2 hr1 hr2 hd
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have hY : 0 < val y := lt_of_lt_of_le (by positivity) hY1
  have hG := far_kl hX hY (by norm_num : (0 : ℝ) < 32) hd
  have hF : F true (val x) (val y) = val x * Real.log (val x / val y) - (val x - val y) := by simp [F]
  rw [← hF] at hG
  have aG : |val x * Real.log (val x / val y)| = val x * |Real.log (val x / val y)| := by
    rw [abs_mul, abs_of_pos hX]
  have eK : farK true b W x y =
      (t2s (x * (lnPair b W (x / y)).1) (-(t2s x (-y)).1)).1 +
        ((farT b x y (x / y) (lnPair b W (x / y)).1 (lnPair b W (x / y)).2 - (t2s x (-y)).2) +
          (t2s (x * (lnPair b W (x / y)).1) (-(t2s x (-y)).1)).2) := rfl
  rw [eK]
  set P := x * (lnPair b W (x / y)).1
  set t := farT b x y (x / y) (lnPair b W (x / y)).1 (lnPair b W (x / y)).2
  set G := val x * |Real.log (val x / val y)|
  set A := val x * Real.log (val x / val y)
  set Φ := F true (val x) (val y)
  have G0 : 0 ≤ G := le_trans (by positivity) G1
  have Φ0 : 0 ≤ Φ := by linarith only [hG, G0]
  have hD : |val x - val y| ≤ 66 * Φ := by
    have := abs_sub A Φ
    rw [hF, sub_sub_cancel, ← hF, aG, abs_of_nonneg Φ0] at this; linarith only [this, hG]
  have n9 : (2 : ℝ) ^ 490 * 100 ≤ 2 ^ 900 := by norm_num
  have n1 : (2 : ℝ) ^ 900 * 100 ≤ 2 ^ 1000 := by norm_num
  have p0 : (0 : ℝ) < 2 ^ 490 := by positivity
  have p8 : (2 : ℝ) ^ 480 ≤ 2 ^ 490 := by norm_num
  have hT : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * Φ :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left (by linarith only [G1, hG] : 1 / 2 ^ 486 / 65 ≤ Φ) (by positivity))
  have vy : val (-y) = -val y := val_neg fy
  obtain ⟨d1, d2, d3, d4⟩ := t2s_spec fx (neg_fin fy) (by rw [abs_of_pos hX]; linarith only [hX2, n9, p0, p8])
    (by rw [vy, abs_neg, abs_of_pos hY]; linarith only [hY2, n9, p0, p8])
  have r1 := rerr (val x + val (-y))
  rw [← d3] at r1
  rw [vy, ← sub_eq_add_neg] at r1 d4
  set dh := (t2s x (-y)).1
  set de := (t2s x (-y)).2
  have a1 : |val de| ≤ 1 / 2 ^ 53 * |val x - val y| + 1 / 2 ^ 1000 := by
    rw [show val de = -(val dh - (val x - val y)) by linarith only [d4], abs_neg]; exact r1
  have a2 := abs_sub_abs_le_abs_sub (val dh) (val x - val y)
  have hD2 : |val x - val y| ≤ 2 ^ 480 * 2 := by
    have := abs_sub (val x) (val y)
    rw [abs_of_pos hX, abs_of_pos hY] at this; linarith only [this, hX2, hY2]
  have T1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have a3 : |val dh| ≤ 2 ^ 490 * 4 := by linarith only [a2, r1, hD2, p8, p0, T1, (by norm_num : (1 : ℝ) ≤ 2 ^ 490)]
  have vd : val (-dh) = -val dh := val_neg d1
  obtain ⟨s1, s2, s3, s4⟩ := t2s_spec fP (neg_fin d1) (by linarith only [bP, G2, n9, p0])
    (by rw [vd, abs_neg]; linarith only [a3, n9, p0])
  have r2 := rerr (val P + val (-dh))
  rw [← s3] at r2
  rw [vd, ← sub_eq_add_neg] at r2 s4
  set S := (t2s P (-dh)).1
  set Se := (t2s P (-dh)).2
  -- `P - dh` is near the function
  have a4 : |val P - val dh| ≤ 2 * Φ := by
    have t1 := abs_sub_abs_le_abs_sub (val P - val dh) Φ
    have t2 := abs_add4 (val P + val t - A) (-val t) (val de) 0
    rw [show val P + val t - A + -val t + val de + 0 = val P - val dh - Φ by rw [hF]; linarith only [d4],
      abs_neg, abs_zero] at t2
    rw [abs_of_nonneg Φ0] at t1
    linarith only [t1, t2, e, bt, a1, hD, hG, hT, Φ0, G0]
  have a5 : |val Se| ≤ 1 / 2 ^ 53 * (2 * Φ) + 1 / 2 ^ 1000 := by
    rw [show val Se = -(val S - (val P - val dh)) by linarith only [s4], abs_neg]
    linarith only [r2, a4]
  have ΦB : Φ ≤ 2 ^ 490 * 4 := by
    have := abs_sub A (val x - val y)
    rw [← hF, aG, abs_of_nonneg Φ0] at this
    linarith only [this, G2, hD2, p8, p0]
  have a6 := abs_sub (val t) (val de)
  obtain ⟨f1, -, e1⟩ := op_sub ft d2 (by linarith only [a6, bt, a1, hD, G2, ΦB, T1, n9, n1, p0, G0, Φ0, hT])
  have a7 := abs_sub_abs_le_abs_sub (val (t - de)) (val t - val de)
  have a8 := abs_add_le (val (t - de)) (val Se)
  have b1 : |val t - val de| ≤ 41 / 100 / 2 ^ 10 * (65 * Φ) := by linarith only [a6, bt, a1, hD, hG, hT, Φ0]
  have b2 : |val (t - de) + val Se| ≤ 42 / 100 / 2 ^ 10 * (65 * Φ) := by
    linarith only [a7, a8, b1, e1, a5, hT, Φ0]
  obtain ⟨f2, -, e2⟩ := op_add f1 s2 (by linarith only [b2, ΦB, n9, n1, p0, Φ0])
  have a9 := abs_sub_abs_le_abs_sub (val (t - de + Se)) (val (t - de) + val Se)
  have a10 := abs_sub_abs_le_abs_sub (val S) (val P - val dh)
  have a11 := abs_add_le (val S) (val (t - de + Se))
  obtain ⟨f3, v3, -⟩ := op_add s1 f2 (by linarith only [a9, a10, a11, r2, a4, b2, e2, ΦB, hT, n9, n1, p0, Φ0])
  have lowΦ : (1 : ℝ) / 2 ^ 500 ≤ Φ := le_trans (by norm_num) (by linarith only [G1, hG] : 1 / 2 ^ 486 / 65 ≤ Φ)
  rw [abs_of_nonneg Φ0]
  refine ⟨⟨f3, _, v3, ?_⟩, lowΦ⟩
  rw [abs_of_nonneg Φ0]
  rw [show val S + val (t - de + Se) - Φ = (val (t - de + Se) - (val (t - de) + val Se)) +
    (val (t - de) - (val t - val de)) + (val P + val t - A) + 0 by rw [hF]; linarith only [d4, s4]]
  have t := abs_add4 (val (t - de + Se) - (val (t - de) + val Se)) (val (t - de) - (val t - val de))
    (val P + val t - A) 0
  rw [abs_zero] at t
  linarith only [t, e1, e2, e, b1, b2, hG, hT, Φ0]

end Mathri.Special.RelEntr.F64

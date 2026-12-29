/-
The binary32 `lbeta` for a small `b` (docs/lbeta.md): for `2^-150 ≤ b < 2^-30`, `lSmall` is within `2^-26·|log B(a, b)|` of
`log B(a, b)` (`lSmall_spec`).
-/
module

public import Mathri.Special.Lbeta.F32.Fn
import Mathri.Special.Beta.F64.Bounds
import Mathri.Special.Beta.F64.Log
import Mathri.F64.TwoSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Lbeta.F32

open Mathri.IR Mathri.F64 Mathri.Special.Beta Mathri.Special.Beta.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounding, relatively. -/
private theorem rel {z v : ℝ} (h : |z - v| ≤ 1 / 2 ^ 53 * |v| + 1 / 2 ^ 1000) (h0 : 1 / 2 ^ 400 ≤ v) :
    v * (1 - 1 / 2 ^ 52) ≤ z ∧ z ≤ v * (1 + 1 / 2 ^ 52) := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) h0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 400) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have m := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  rw [abs_of_pos v0] at h
  generalize (1 : ℝ) / 2 ^ 1000 = T at *
  generalize (1 : ℝ) / 2 ^ 400 = U at *
  have := abs_le.1 h
  constructor <;> linarith only [this.1, this.2, t, m]

/-- The argument of the logarithm. -/
private theorem q_ok {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 1 / 2 ^ 150 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 1 / 2 ^ 30)
    (hx : val x ≤ 2 ^ 128) :
    Fin64 ((x + y) / (x * y)) ∧ 2 ^ 30 ≤ 1 / val x + 1 / val y ∧ 1 / val x + 1 / val y ≤ 2 ^ 151 ∧
      (1 / val x + 1 / val y) * (1 - 1 / 2 ^ 49) ≤ val ((x + y) / (x * y)) ∧
      val ((x + y) / (x * y)) ≤ (1 / val x + 1 / val y) * (1 + 1 / 2 ^ 49) := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have x0 := y0.trans_le hyx
  have b1000 : (2 : ℝ) ^ 160 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p1 : val x * val y ≤ 2 ^ 98 := (mul_le_mul hx hy1 y0.le (by positivity)).trans (by norm_num)
  have p0 : (1 : ℝ) / 2 ^ 300 ≤ val x * val y := by
    refine le_trans ?_ (mul_le_mul (hy.trans hyx) hy (by positivity) x0.le)
    norm_num
  have pp := mul_pos x0 y0
  obtain ⟨g1, -, e1⟩ := op_add fx fy (by
    rw [abs_of_pos (by linarith only [x0, y0])]
    linarith only [hx, hyx, b1000, show (2 : ℝ) ^ 128 * 2 ≤ 2 ^ 160 by norm_num])
  obtain ⟨g2, -, e2⟩ := op_mul fx fy (by rw [abs_of_pos pp]; exact p1.trans ((by norm_num : (2 : ℝ) ^ 98 ≤ 2 ^ 160).trans b1000))
  have lo : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  obtain ⟨s1, s2⟩ := rel e1 (by linarith only [x0, hy, lo, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 150 from one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)])
  obtain ⟨m1, m2⟩ := rel e2 (lo.trans p0)
  have hR : 1 / val x + 1 / val y = (val x + val y) / (val x * val y) := by field_simp; ring
  have r1 : (2 : ℝ) ^ 30 ≤ 1 / val y := by rw [le_div_iff₀ y0]; have := mul_le_mul_of_nonneg_left hy1 (show (0 : ℝ) ≤ 2 ^ 30 by positivity); norm_num at this ⊢; exact this
  have r2 : 1 / val y ≤ 2 ^ 150 := by rw [div_le_iff₀ y0]; have := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2 ^ 150 by positivity); norm_num at this ⊢; exact this
  have r3 : 1 / val x ≤ 1 / val y := one_div_le_one_div_of_le y0 hyx
  have r4 : 0 < 1 / val x := by positivity
  have R1 : (2 : ℝ) ^ 30 ≤ 1 / val x + 1 / val y := by linarith only [r1, r4]
  have R2 : 1 / val x + 1 / val y ≤ 2 ^ 151 := by linarith only [r2, r3, show (2 : ℝ) ^ 151 = 2 * 2 ^ 150 by norm_num]
  have s0 : 0 < val x + val y := by linarith only [x0, y0]
  have c0 : (0 : ℝ) < 1 - 1 / 2 ^ 52 := by norm_num
  have m0 : 0 < val (x * y) := lt_of_lt_of_le (mul_pos pp c0) m1
  generalize hRe : 1 / val x + 1 / val y = R at *
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) R1
  have hs : val x + val y = R * (val x * val y) := by rw [hR]; field_simp
  -- the quotient of the rounded values
  have q1 : R * (1 - 3 / 2 ^ 52) ≤ val (x + y) / val (x * y) := by
    rw [le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_left m2 (show 0 ≤ R * (1 - 3 / 2 ^ 52) from mul_nonneg R0.le (by norm_num))
    rw [hs] at s1
    have w := mul_pos R0 pp
    norm_num at this s1 ⊢
    linarith only [this, s1, w]
  have q2 : val (x + y) / val (x * y) ≤ R * (1 + 3 / 2 ^ 52) := by
    rw [div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left m1 (show 0 ≤ R * (1 + 3 / 2 ^ 52) from mul_nonneg R0.le (by norm_num))
    rw [hs] at s2
    have w := mul_pos R0 pp
    norm_num at this s2 ⊢
    linarith only [this, s2, w]
  have q3 : (1 : ℝ) ≤ val (x + y) / val (x * y) := by
    norm_num at q1 R1 ⊢; linarith only [q1, R1]
  have q4 : val (x + y) / val (x * y) ≤ 2 ^ 160 := by
    norm_num at q2 R2 ⊢; linarith only [q2, R2]
  have g3 : Fin64 ((x + y) / (x * y)) := div_fin g1 g2 m0.ne' (by
    rw [abs_of_pos (by linarith only [q3])]
    exact q4.trans ((pow_le_pow_right₀ (by norm_num) (show 160 ≤ 1023 by norm_num)).trans (by norm_cast)))
  have e3 := rerr (val (x + y) / val (x * y))
  rw [← div_val g2 g3] at e3
  obtain ⟨t1, t2⟩ := rel e3 (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) q3)
  refine ⟨g3, R1, R2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right q1 c0.le
    norm_num at this t1 ⊢
    linarith only [this, t1, R0]
  · have := mul_le_mul_of_nonneg_right q2 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by positivity)
    norm_num at this t2 ⊢
    linarith only [this, t2, R0]

private theorem log_near {R Q : ℝ} (hR : 0 < R) (h1 : R * (1 - 1 / 2 ^ 49) ≤ Q) (h2 : Q ≤ R * (1 + 1 / 2 ^ 49)) :
    |Real.log Q - Real.log R| ≤ 1 / 2 ^ 48 := by
  have Q0 : 0 < Q := lt_of_lt_of_le (mul_pos hR (by norm_num)) h1
  have a := Real.log_le_sub_one_of_pos (div_pos Q0 hR)
  have b := Real.log_le_sub_one_of_pos (div_pos hR Q0)
  rw [Real.log_div Q0.ne' hR.ne'] at a
  rw [Real.log_div hR.ne' Q0.ne'] at b
  have a1 : Q / R ≤ 1 + 1 / 2 ^ 49 := by rw [div_le_iff₀ hR]; linarith only [h2]
  have b1 : R / Q ≤ 1 + 1 / 2 ^ 48 := by
    rw [div_le_iff₀ Q0]
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 48 by positivity)
    norm_num at this ⊢
    linarith only [this, hR]
  rw [abs_le]
  constructor
  · linarith only [b, b1]
  · linarith only [a, a1, show (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 48 by norm_num]

/-- **A small `b`.** -/
theorem lSmall_spec (f : Bool) {Td : List (BitVec 64)} (hTd : ddTabOK Td = true) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hy : 1 / 2 ^ 150 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 1 / 2 ^ 30) (hx : val x ≤ 2 ^ 128) :
    Fin64 (lSmall f Td x y) ∧ |val (lSmall f Td x y) - lB (val x) (val y)| ≤ 1 / 2 ^ 26 * |lB (val x) (val y)| := by
  obtain ⟨g, R1, R2, q1, q2⟩ := q_ok fx fy hy hyx hy1 hx
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have t := lB_small y0 hy1 hyx hx
  unfold lSmall
  generalize (x + y) / (x * y) = Q at *
  generalize 1 / val x + 1 / val y = R at *
  generalize lB (val x) (val y) = L at *
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) R1
  have n := log_near R0 q1 q2
  have hlo := Real.log_le_log (by positivity) R1
  have hhi := Real.log_le_log R0 R2
  rw [Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  have l1 := Mathri.Real.log2_lt
  have l2 := Mathri.Real.log2_gt
  have Q1 : 2 ≤ val Q := by norm_num at q1 R1 ⊢; linarith only [q1, R1]
  have n' := abs_le.1 n
  have k48 : (1 : ℝ) / 2 ^ 48 ≤ 1 / 100 := by norm_num
  have lq0 : 0 < Real.log (val Q) := by linarith only [n'.1, hlo, l2, k48]
  have lq1 : Real.log (val Q) ≤ 105 := by linarith only [n'.2, hhi, l1, k48]
  obtain ⟨A, -⟩ := lnF_ap f hTd g (le_trans (by
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by linarith only [Q1] : (1 : ℝ) ≤ val Q)) (by linarith only [Q1])
    (M := 110) (by rw [abs_of_pos lq0]; norm_num; linarith only [lq1])
  have ae := abs_le.1 A.err
  have sz : |val (lnF f Td Q).1 + val (lnF f Td Q).2| ≤ 106 := by
    rw [abs_le]; norm_num at ae
    constructor <;> linarith only [ae.1, ae.2, lq0, lq1]
  obtain ⟨g', -, e⟩ := op_add A.f1 A.f2 (sz.trans ((by norm_num : (106 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨g', ?_⟩
  have e' := abs_le.1 (e.trans (add_le_add (mul_le_mul_of_nonneg_left sz (by positivity))
    (one_div_pow_le_one_div_pow_of_le (by norm_num) (show 60 ≤ 1000 by norm_num))))
  have t' := abs_le.1 t
  have L0 : 20 ≤ L := by
    norm_num at t'
    linarith only [t'.1, hlo, l2]
  rw [abs_of_pos (show 0 < L by linarith only [L0]), abs_le]
  norm_num at ae e' n' t' ⊢
  constructor <;> linarith only [ae.1, ae.2, e'.1, e'.2, n'.1, n'.2, t'.1, t'.2, L0]

end Mathri.Special.Lbeta.F32

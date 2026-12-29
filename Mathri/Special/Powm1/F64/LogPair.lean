/-
`log a` of a binary64 `a` as a pair, relatively, from the pair of `log2 a` (`natPair_spec`), for the binary64 `powm1`.
-/
module

public import Mathri.Special.Powm1.F64.Fn
public import Mathri.F64.EFT
import Mathri.Log.F64.Spec
import Mathri.Log2.F64.Spec
import Mathri.Special.F64.XLogDdSpec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.F64 Mathri.F64.XLog FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `rn_err` with a smaller number: the proofs below check faster. -/
theorem rn_err' (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 130 :=
  (rn_err z).trans (by gcongr <;> norm_num)

/-- `log2` of a binary64 other than 1. -/
theorem logb_far {a : ℝ} (hg : OnGrid a) (ha : 0 < a) (h1 : a ≠ 1) : 1 / 2 ^ 53 ≤ |Real.logb 2 a| := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have key : 1 / 2 ^ 53 ≤ |Real.log a| := by
    have hfar : a ≤ 1 - 1 / 2 ^ 53 ∨ 1 + 1 / 2 ^ 52 ≤ a := by
      by_contra h
      push Not at h
      have := grid_eq_pow (j := 0) hg (by norm_num; linarith only [h.1]) (by norm_num; linarith only [h.2])
      exact h1 (by simpa using this)
    rcases hfar with hb | hb
    · have := Real.log_le_sub_one_of_pos ha
      have := neg_abs_le (Real.log a)
      linarith only [this, hb, ‹Real.log a ≤ a - 1›]
    · have hl := Real.one_sub_inv_le_log_of_pos ha
      have hi : a⁻¹ ≤ (1 + 1 / 2 ^ 52)⁻¹ := inv_anti₀ (by norm_num) hb
      have : (1 : ℝ) / 2 ^ 53 < 1 - (1 + 1 / 2 ^ 52)⁻¹ := by norm_num
      linarith only [hl, hi, this, le_abs_self (Real.log a)]
  rw [Real.logb, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  refine le_trans ?_ key
  have := mul_le_mul_of_nonneg_left hL1.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [this]

/-- **`log a`** as a pair, relatively. -/
theorem natPair_spec {h l : Binary64} {Y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - Y| ≤ 37 / 2 ^ 69 * |Y|) (hl : |val l| ≤ 1 / 2 ^ 52 * |Y|) (h1 : 1 / 2 ^ 53 ≤ |Y|)
    (h2 : |Y| ≤ 1074) :
    Fin64 (natPair h l).1 ∧ Fin64 (natPair h l).2 ∧
      |val (natPair h l).1 + val (natPair h l).2 - Y * Real.log 2| ≤ 1 / 2 ^ 63 * |Y * Real.log 2| ∧
      |val (natPair h l).2| ≤ 1 / 2 ^ 50 * |Y * Real.log 2| := by
  obtain ⟨fH, fL, hL, hLL, hH1, hH2⟩ := lnw64_spec
  have l0 := Mathri.Real.log2_pos
  have l1 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have l2 : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have t0 := abs_nonneg Y
  have aH : |val (d64 wLnH)| ≤ 7 / 10 := by rw [abs_of_nonneg (by linarith only [hH1])]; exact hH2
  have hb : |val h| ≤ 101 / 100 * |Y| := by
    have q := abs_add_three (val h + val l - Y) Y (-val l)
    rw [show val h + val l - Y + Y + -val l = val h by ring, abs_neg] at q
    linarith only [q, hk, hl, t0]
  have m1 : |val h * val (d64 wLnH)| ≤ 71 / 100 * |Y| := by
    rw [abs_mul]; have := mul_le_mul hb aH (abs_nonneg _) (by positivity); linarith only [this, t0]
  have big : ∀ {v : ℝ}, |v| ≤ 2000 → |v| ≤ 2 ^ (1023 : ℤ) := fun hv => hv.trans (by norm_num)
  obtain ⟨fp, fT, eT⟩ := dkP_near fh fH (hb.trans (by norm_num; linarith only [h2]))
    (aH.trans (by norm_num)) (m1.trans (by norm_num; linarith only [h2]))
  replace eT := eT.trans (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 130)
  have m2 : |val h * val (d64 wLnL)| ≤ 102 / 100 / 2 ^ 55 * |Y| := by
    rw [abs_mul]; have := mul_le_mul hb hLL (abs_nonneg _) (by positivity); linarith only [this, t0]
  have m3 : |val l * val (d64 wLnH)| ≤ 7 / 10 / 2 ^ 52 * |Y| := by
    rw [abs_mul]; have := mul_le_mul hl aH (abs_nonneg _) (by positivity); linarith only [this]
  have f2 : Fin64 (h * d64 wLnL) := mul_fin fh fL (big (by linarith only [m2, h2, t0]))
  have f3 : Fin64 (l * d64 wLnH) := mul_fin fl fH (big (by linarith only [m3, h2, t0]))
  have r1 := rn_err' (val h * val (d64 wLnH)); rw [← mul_val fp] at r1
  have r2 := rn_err' (val h * val (d64 wLnL)); rw [← mul_val f2] at r2
  have r3 := rn_err' (val l * val (d64 wLnH)); rw [← mul_val f3] at r3
  unfold natPair
  dsimp only
  set p := h * d64 wLnH
  set T := dkP h (d64 wLnH) p
  set a := h * d64 wLnL
  set b := l * d64 wLnH
  have a2 : |val a| ≤ 103 / 100 / 2 ^ 55 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val a) (val h * val (d64 wLnL)); linarith only [this, r2, m2, h1]
  have a3 : |val b| ≤ 71 / 100 / 2 ^ 52 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val b) (val l * val (d64 wLnH)); linarith only [this, r3, m3, h1]
  have ab := abs_add_le (val a) (val b)
  have fab : Fin64 (a + b) := add_fin f2 f3 (big (by linarith only [ab, a2, a3, h2, t0]))
  have r4 := rn_err' (val a + val b); rw [← add_val fab] at r4
  have a4 : |val (a + b)| ≤ 85 / 100 / 2 ^ 52 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b); linarith only [this, r4, ab, a2, a3, h1]
  have aT : |val T| ≤ 36 / 100 / 2 ^ 52 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val T) (val h * val (d64 wLnH) - val p)
    rw [abs_sub_comm (val h * val (d64 wLnH))] at this
    linarith only [this, eT, r1, m1, h1]
  have tab := abs_add_le (val T) (val (a + b))
  have fq : Fin64 (T + (a + b)) := add_fin fT fab (big (by linarith only [tab, a4, aT, h2, t0]))
  have r5 := rn_err' (val T + val (a + b)); rw [← add_val fq] at r5
  have yl : |Y * Real.log 2| = |Y| * Real.log 2 := by rw [abs_mul, abs_of_pos l0]
  have yl2 := mul_le_mul_of_nonneg_left l2 t0
  refine ⟨fp, fq, ?_, ?_⟩
  · have n1 : |val h * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2)| ≤ 2 / 2 ^ 108 * |Y| := by
      rw [abs_mul]; have := mul_le_mul hb hL (abs_nonneg _) (by positivity); linarith only [this, t0]
    have n2 : |val l * (val (d64 wLnH) - Real.log 2)| ≤ 1 / 2 ^ 104 * |Y| := by
      have : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
        have a := abs_le.1 hL; have b := abs_le.1 hLL
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
      rw [abs_mul]
      have := mul_le_mul hl this (abs_nonneg _) (by positivity); linarith only [this, t0]
    have n3 : |(val h + val l - Y) * Real.log 2| ≤ 37 / 2 ^ 69 * (|Y| * Real.log 2) := by
      rw [abs_mul, abs_of_pos l0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk l0.le
    have q := abs_le.1 n1; have q2 := abs_le.1 n2; have q3 := abs_le.1 n3; have q4 := abs_le.1 eT
    have q5 := abs_le.1 r2; have q6 := abs_le.1 r3; have q7 := abs_le.1 r4; have q8 := abs_le.1 r5
    rw [yl]
    generalize |Y| * Real.log 2 = M at *
    rw [abs_le]
    constructor <;> linarith only [q.1, q.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2,
      q8.1, q8.2, m2, m3, ab, a2, a3, tab, a4, aT, h1, yl2, t0]
  · have := abs_sub_abs_le_abs_sub (val (T + (a + b))) (val T + val (a + b))
    rw [yl]
    linarith only [this, r5, tab, a4, aT, h1, yl2]

end Mathri.Special.Powm1.F64

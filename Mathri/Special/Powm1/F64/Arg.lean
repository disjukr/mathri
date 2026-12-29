/-
The exponent of the binary64 `powm1` near 0, for `X = y·log2 a`:

* `tl_small`: `|tl| ≤ 2^-51·|th|` for `2^-30 ≤ |th| ≤ 1`;
* `nearC_spec`: `near` is within an ulp of `2^X - 1` for `2^-30 ≤ |th| < 1/8`;
* `tiny_spec`: `tiny` is, for `|X| ≤ 2^-29`, at every size of `y` and of the result.
-/
module

public import Mathri.Special.Powm1.F64.Fn
public import Mathri.Log2.F64.Kernel
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.P0.Spec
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

set_option maxRecDepth 100000 in
/-- The pair is `pow`'s. -/
theorem logP_eq (nf : Bool) (L : L64Words) (ax : BitVec 64) : logP nf L ax = (pdHn nf L ax, pdLn nf L ax) := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold logP pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- The word of 1. -/
theorem word_one {ax : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (h : val (ofW64 ax) = 1) :
    ax = 0x3ff0000000000000#64 := by
  have hb := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num))
  have w1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  rw [h, abs_one, w1, toNatBits_ofW64] at hb
  have s := (val_word_sign (ofW64 ax) hx).2.1
  rw [toNatBits_ofW64] at s
  have l63 : ax.toNat < 2 ^ 63 := by by_contra hh; linarith only [s (not_lt.1 hh), hpos]
  rw [Nat.mod_eq_of_lt l63] at hb
  apply BitVec.eq_of_toNat_eq
  show ax.toNat = 0x3ff0000000000000
  rcases Nat.lt_trichotomy ax.toNat 0x3ff0000000000000 with c | c | c
  · exact absurd (hb.1 c) (lt_irrefl _)
  · exact c
  · exact absurd (hb.2.2 c) (lt_irrefl _)

variable {nf : Bool} {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **The low word** of the exponent, relatively. -/
theorem tl_small (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64)
    (h1 : 1 / 2 ^ 30 ≤ |val (pdTh nf L ax y)|) (h2 : |val (pdTh nf L ax y)| ≤ 1) :
    |val (pdTl nf L ax y)| ≤ 1 / 2 ^ 51 * |val (pdTh nf L ax y)| := by
  obtain ⟨fhn, fln, hK, hln, -, -, hhnb⟩ := pd_hn hI hx hpos (nf := nf)
  obtain ⟨fth, ftl, -, ht⟩ := pd_t hI hx hpos fy hy (h2.trans (by norm_num)) (nf := nf)
  obtain ⟨-, hcr⟩ := pd_crude hI hx hpos fy hy (nf := nf)
  have eth : |val (pdTh nf L ax y) - val y * val (pdHn nf L ax)| ≤ |val y * val (pdHn nf L ax)| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show val (pdTh nf L ax y) = _ from mul_val (a := y) (b := pdHn nf L ax) fth]; exact rn_err _
  have hη := η_le
  set th := val (pdTh nf L ax y)
  set tl := val (pdTl nf L ax y)
  set Lg := Real.logb 2 (val (ofW64 ax))
  set hn := val (pdHn nf L ax)
  set ln := val (pdLn nf L ax)
  have y0 := abs_nonneg (val y)
  -- `|X| ≤ 1.01·|th|`
  have hX : |val y * Lg| ≤ 101 / 100 * |th| := by
    have := abs_sub_abs_le_abs_sub (val y * Lg) th; linarith only [this, hcr, h1]
  have e1 : |val y * (hn + ln) - val y * Lg| ≤ 1 / 2 ^ 63 * |th| := by
    rw [← mul_sub, abs_mul]
    have k := mul_le_mul_of_nonneg_left hK y0
    rw [show |val y| * (37 / 2 ^ 69 * |Lg|) = 37 / 2 ^ 69 * |val y * Lg| by rw [abs_mul]; ring] at k
    linarith only [k, hX, abs_nonneg th]
  have e2 : |val y * ln| ≤ 102 / 100 / 2 ^ 53 * |th| := by
    rw [abs_mul]
    have k := mul_le_mul_of_nonneg_left hln y0
    have k2 : |val y| * |hn + ln| ≤ 1015 / 1000 * |th| := by
      rw [← abs_mul]
      have := abs_sub_abs_le_abs_sub (val y * (hn + ln)) (val y * Lg)
      linarith only [this, e1, hX, abs_nonneg th]
    have k3 : |val y| * η ≤ 1 / 2 ^ 136 := by
      have := mul_le_mul hy hη (by positivity) (by positivity); exact this.trans (by norm_num)
    linarith only [k, k2, k3, h1]
  have e3 : |val y * hn| ≤ 103 / 100 * |th| := by
    have := abs_sub_abs_le_abs_sub (val y * hn) th
    rw [abs_sub_comm] at this
    linarith only [this, eth, h1, abs_nonneg (val y * hn)]
  have k1 := abs_le.1 ht
  have k2 := abs_le.1 e1
  have k3 := abs_le.1 e2
  have k4 := abs_le.1 eth
  rw [abs_le]
  constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, e3, hX, h1]

/-- **`(th + tl)·log 2`** as a pair. -/
private theorem expPair_spec {th tl : Binary64} {X : ℝ} (fth : Fin64 th) (ftl : Fin64 tl) (h1 : 1 / 2 ^ 30 ≤ |val th|)
    (h2 : |val th| ≤ 1 / 8) (htl : |val tl| ≤ 1 / 2 ^ 51 * |val th|)
    (hX : |val th + val tl - X| ≤ 37 / 2 ^ 69 * |X| + 1 / 2 ^ 90) :
    Fin64 (expPair nf th tl).1 ∧ Fin64 (expPair nf th tl).2 ∧ 1 / 2 ^ 32 ≤ |val (expPair nf th tl).1| ∧
      |val (expPair nf th tl).1| ≤ 7 / 80 ∧
      |val (expPair nf th tl).2| ≤ 1 / 2 ^ 50 * |val (expPair nf th tl).1| ∧
      |val (expPair nf th tl).1 + val (expPair nf th tl).2 - X * Real.log 2| ≤ 1 / 2 ^ 59 * |val (expPair nf th tl).1| := by
  obtain ⟨fH, fL, hL, hLL, hH1, hH2⟩ := lnw64_spec
  have t0 := abs_nonneg (val th)
  have aH : |val (d64 wLnH)| ≤ 7 / 10 := by rw [abs_of_nonneg (by linarith only [hH1])]; exact hH2
  have m1 : |val th * val (d64 wLnH)| ≤ 7 / 10 * |val th| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right aH t0
  have m1' : 69 / 100 * |val th| ≤ |val th * val (d64 wLnH)| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hH1] : 0 ≤ val (d64 wLnH)), mul_comm]
    exact mul_le_mul_of_nonneg_left hH1 t0
  obtain ⟨fp, fT, eT⟩ := pdTP_spec nf fth fH (h2.trans (by norm_num)) (aH.trans (by norm_num))
    (by linarith only [m1, h2])
  have m2 : |val th * val (d64 wLnL)| ≤ 1 / 2 ^ 55 * |val th| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hLL t0
  have m3 : |val tl * val (d64 wLnH)| ≤ 7 / 10 / 2 ^ 51 * |val th| := by
    rw [abs_mul]; have := mul_le_mul htl aH (abs_nonneg _) (by positivity); linarith only [this]
  have f2 : Fin64 (th * d64 wLnL) := mul_fin fth fL (le_2_1023 (by linarith only [m2, h2]))
  have f3 : Fin64 (tl * d64 wLnH) := mul_fin ftl fH (le_2_1023 (by linarith only [m3, h2]))
  have r1 := rn_err (val th * val (d64 wLnH)); rw [← mul_val fp] at r1
  have r2 := rn_err (val th * val (d64 wLnL)); rw [← mul_val f2] at r2
  have r3 := rn_err (val tl * val (d64 wLnH)); rw [← mul_val f3] at r3
  unfold expPair
  dsimp only
  set p := th * d64 wLnH
  set T := pdTP nf th (d64 wLnH) p
  set a := th * d64 wLnL
  set b := tl * d64 wLnH
  have a2 : |val a| ≤ 101 / 100 / 2 ^ 55 * |val th| := by
    have := abs_sub_abs_le_abs_sub (val a) (val th * val (d64 wLnL)); linarith only [this, r2, m2, h1]
  have a3 : |val b| ≤ 71 / 100 / 2 ^ 51 * |val th| := by
    have := abs_sub_abs_le_abs_sub (val b) (val tl * val (d64 wLnH)); linarith only [this, r3, m3, h1]
  have ab := abs_add_le (val a) (val b)
  have fab : Fin64 (a + b) := add_fin f2 f3 (le_2_1023 (by linarith only [ab, a2, a3, h2]))
  have r4 := rn_err (val a + val b); rw [← add_val fab] at r4
  have a4 : |val (a + b)| ≤ 78 / 100 / 2 ^ 51 * |val th| := by
    have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b); linarith only [this, r4, ab, a2, a3, h1]
  have aT : |val T| ≤ 18 / 100 / 2 ^ 51 * |val th| := by
    have := abs_sub_abs_le_abs_sub (val T) (val th * val (d64 wLnH) - val p)
    rw [abs_sub_comm (val th * val (d64 wLnH))] at this
    linarith only [this, eT, r1, m1, h1]
  have tab := abs_add_le (val T) (val (a + b))
  have fq : Fin64 (T + (a + b)) := add_fin fT fab (le_2_1023 (by linarith only [tab, a4, aT, h2]))
  have r5 := rn_err (val T + val (a + b)); rw [← add_val fq] at r5
  have p1 : 68 / 100 * |val th| ≤ |val p| := by
    have := abs_sub_abs_le_abs_sub (val th * val (d64 wLnH)) (val p)
    rw [abs_sub_comm] at this; linarith only [this, r1, m1, m1', h1]
  have hLu : val (d64 wLnH) ≤ 69315 / 100000 := by
    have l1 := Real.log_two_lt_d9
    linarith only [(abs_le.1 hL).2, (abs_le.1 hLL).1, l1]
  have p2 : |val p| ≤ 7 / 80 := by
    have := abs_sub_abs_le_abs_sub (val p) (val th * val (d64 wLnH))
    have m : |val th * val (d64 wLnH)| ≤ 1 / 8 * (69315 / 100000) := by
      rw [abs_mul]
      exact mul_le_mul h2 (by rw [abs_of_nonneg (by linarith only [hH1])]; exact hLu) (abs_nonneg _) (by norm_num)
    linarith only [this, r1, m]
  refine ⟨fp, fq, by linarith only [p1, h1], p2, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (T + (a + b))) (val T + val (a + b))
    linarith only [this, r5, tab, a4, aT, p1, h1]
  · -- `th·(H + L) + tl·H` against `(th + tl)·log 2`
    have l0 := Mathri.Real.log2_pos
    have l1 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
    have n1 : |val th * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2)| ≤ 1 / 2 ^ 108 * |val th| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hL t0
    have n2 : |val tl * (val (d64 wLnH) - Real.log 2)| ≤ 1 / 2 ^ 104 * |val th| := by
      have : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
        have a := abs_le.1 hL; have b := abs_le.1 hLL
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
      rw [abs_mul]
      have := mul_le_mul htl this (abs_nonneg _) (by positivity); linarith only [this, t0]
    have Xb : |X| ≤ 2 * |val th| := by
      have q1 := abs_sub_abs_le_abs_sub X (val th + val tl)
      have q2 := abs_add_le (val th) (val tl)
      rw [abs_sub_comm] at q1; linarith only [q1, q2, hX, htl, h1]
    have n3 : |(val th + val tl - X) * Real.log 2| ≤ (74 / 2 ^ 69 * |val th| + 1 / 2 ^ 90) * (6932 / 10000) := by
      rw [abs_mul, abs_of_pos l0]
      exact mul_le_mul (hX.trans (by linarith only [Xb])) l1 l0.le (by positivity)
    have q := abs_le.1 n1; have q2 := abs_le.1 n2; have q3 := abs_le.1 n3; have q4 := abs_le.1 eT
    have q5 := abs_le.1 r2; have q6 := abs_le.1 r3; have q7 := abs_le.1 r4; have q8 := abs_le.1 r5
    rw [abs_le]
    constructor <;> linarith only [q.1, q.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2,
      q8.1, q8.2, m2, m3, ab, a2, a3, tab, a4, aT, p1, h1]

/-- **Near 0.** -/
theorem nearC_spec {th tl : Binary64} {X : ℝ} (fth : Fin64 th) (ftl : Fin64 tl) (h1 : 1 / 2 ^ 30 ≤ |val th|)
    (h2 : |val th| ≤ 1 / 8) (htl : |val tl| ≤ 1 / 2 ^ 51 * |val th|)
    (hX : |val th + val tl - X| ≤ 37 / 2 ^ 69 * |X| + 1 / 2 ^ 90) :
    Close64 (near nf th tl) ((2 : ℝ) ^ X - 1) 0 := by
  obtain ⟨f1, f2, a, b, c, d⟩ := expPair_spec (nf := nf) fth ftl h1 h2 htl hX
  obtain ⟨f, e⟩ := near_spec (!nf) f1 f2 a b c d
  rw [← Mathri.Real.two_rpow_eq] at e
  exact .inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩

end Mathri.Special.Powm1.F64

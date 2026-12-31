/-
The binary64 values of the binary32 `log1mexp`, within `2^-26` relatively for a
binary32 `x`, from any `e^x` (`E`), `log(1 + x)` (`L`) and `log x` (`G`) within one ulp:

* `lmQ E L G y = L(-E(y))`, and `G(-y) + y/2` for `-2^-16 ≤ y < 0`.
-/
module

public import Mathri.Special.Exprel.F32.P0.Err
public import Mathri.Log1p.Spec
public import Mathri.Log.Spec
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The error of a value within an ulp: `2^-52` relatively, and `2^-1052` below `2^-1000`. -/
theorem ulp_abs {z : ℝ} (hz : z ≠ 0) : ulp z ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 500 := by
  by_cases h : 1 / 2 ^ 1000 ≤ |z|
  · have := ulp_rel h
    have : (0 : ℝ) ≤ 1 / 2 ^ 500 := by positivity
    linarith
  · push Not at h
    have h0 := abs_nonneg z
    have h2 : |z| < 2 ^ (-1000 : ℤ) := by
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]; exact h
    have h3 := ulp_le_of_lt hz (by norm_num) h2
    have h4 : (2 : ℝ) ^ (-1000 - 53 : ℤ) ≤ 1 / 2 ^ 500 := by
      rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ 1 / 2 ^ 52 * |z| := by positivity
    exact (h3.trans h4).trans (le_add_of_nonneg_left this)

/-! ## `log1mexp` -/

/-- `L(-E(y))` below `-2^-16`, `G(-y) + y/2` from there on. -/
def lmQ (E L G : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if decide (y < f64w wM16) then L (-(E y)) else G (-y) + f64w 0x3fe0000000000000 * y

theorem lmQ_spec {E L G : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) (hG : Mathri.Log.LogSpec64 G 0) {y : Binary64}
    (hy : Fin64 y) (h : val y < 0) (h1 : -104 ≤ val y) (h0 : 1 / 2 ^ 149 ≤ |val y|) :
    Fin64 (lmQ E L G y) ∧
      |val (lmQ E L G y) - log1mexp (val y)| ≤ 1 / 2 ^ 26 * |log1mexp (val y)| := by
  have c2 := lt_w hy dM16
  push_cast at c2
  have Fn := log1mexp_neg h
  have Fg := log1mexp_ge h
  unfold lmQ
  simp only [c2, decide_eq_true_eq]
  by_cases k : val y < -(1 / 2 ^ 16)
  · simp only [k, ite_true]
    obtain ⟨ef, ev, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [h1], by linarith only [h]⟩)
    have hr := expm1_rel (x := val y) (by rw [abs_of_neg h]; linarith only [k])
    have A0 := Real.exp_pos (val y)
    have A1 := exp_lt h
    have hA : 1 / 2 ^ 20 ≤ 1 - Real.exp (val y) := by
      by_cases hs : |val y| ≤ 1
      · have := abs_expm1_ge hs
        rw [abs_of_neg h, abs_of_neg (by linarith only [A1] : Real.exp (val y) - 1 < 0)] at this
        norm_num at k ⊢; linarith only [this, k]
      · have h3 : val y ≤ -1 := by
          push Not at hs; rw [abs_of_neg h] at hs; linarith only [hs]
        have h4 := Real.exp_le_exp.2 h3
        have h5 := Real.exp_neg_one_lt_d9
        norm_num; linarith only [h4, h5]
    set A := Real.exp (val y)
    set e := val (E y)
    obtain ⟨e1, e2⟩ := abs_le.1 ev
    norm_num at e1 e2 hA
    have pA : 0 < 1 - A := by linarith only [A1]
    have pe : 0 < 1 - e := by linarith only [e2, hA, A1]
    have vz : val (-(E y)) = -e := val_neg ef
    obtain ⟨lf, lv⟩ := hL.1 (-(E y)) (neg_fin ef) (by rw [vz]; linarith only [pe])
    rw [zpow_zero, one_mul, vz, ← sub_eq_add_neg] at lv
    have hu := ulp_abs (z := Real.log (1 - e)) (Real.log_neg pe (by
      linarith only [e1, A0])).ne
    refine ⟨lf, ?_⟩
    -- `log(1 - e) - log(1 - A)`
    have hd : |Real.log (1 - e) - Real.log (1 - A)| ≤ 1 / 2 ^ 30 * A := by
      have k1 := Real.log_le_sub_one_of_pos (div_pos pe pA)
      have k2 := Real.log_le_sub_one_of_pos (div_pos pA pe)
      rw [Real.log_div pe.ne' pA.ne'] at k1
      rw [Real.log_div pA.ne' pe.ne'] at k2
      have i1 : (1 - e) / (1 - A) - 1 = (A - e) / (1 - A) := by field_simp; ring
      have i2 : (1 - A) / (1 - e) - 1 = (e - A) / (1 - e) := by field_simp; ring
      rw [i1] at k1; rw [i2] at k2
      have hA2 := mul_le_mul_of_nonneg_left hA A0.le
      have j1 : (A - e) / (1 - A) ≤ 1 / 2 ^ 30 * A := by
        rw [div_le_iff₀ pA]; norm_num; linarith only [hA2, e1, A0]
      have j2 : (e - A) / (1 - e) ≤ 1 / 2 ^ 30 * A := by
        rw [div_le_iff₀ pe]
        have hA3 : A * (1 / 2097152) ≤ A * (1 - e) :=
          mul_le_mul_of_nonneg_left (by linarith only [hA, e2, A1]) A0.le
        norm_num; linarith only [hA3, e2, A0]
      rw [abs_le]; constructor <;> linarith only [k1, k2, j1, j2]
    have hF : log1mexp (val y) = Real.log (1 - A) := rfl
    rw [hF] at Fn Fg ⊢
    set F := Real.log (1 - A)
    set G' := Real.log (1 - e)
    rw [abs_of_neg Fn]
    have s1 := abs_sub_le (val (L (-(E y)))) G' F
    have s2 := abs_sub_abs_le_abs_sub G' F
    rw [abs_of_neg Fn] at s2
    have t500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 200 := inv_pow_le (by norm_num)
    have hAlo := two_pow_le_exp (x := val y) 152 (by norm_num; linarith only [h1])
    norm_num at hu hd t500 hAlo ⊢
    linarith only [s1, s2, lv, hu, hd, t500, hAlo, Fg, A0]
  · simp only [k, ite_false]
    have k' := not_lt.1 k
    obtain ⟨c1, c4⟩ := half_spec
    have hn := log1mexp_near h k'
    have vz : val (-y) = -val y := val_neg hy
    have np : 0 < -val y := by linarith only [h]
    obtain ⟨gf, gv⟩ := hG.1 (-y) (neg_fin hy) (by rw [vz]; exact np)
    rw [zpow_zero, one_mul, vz] at gv
    have l1 : Real.log (-val y) ≤ -11 := by
      have := Real.log_le_log np (by linarith only [k'] : -val y ≤ 1 / 2 ^ 16)
      rw [one_div, Real.log_inv, Real.log_pow] at this
      have hl := Real.log_two_gt_d9
      push_cast at this; linarith only [this, hl]
    have l2 : -(104 : ℝ) ≤ Real.log (-val y) := by
      rw [abs_of_neg h] at h0
      have := Real.log_le_log (by positivity) h0
      rw [one_div, Real.log_inv, Real.log_pow] at this
      have hl := Real.log_two_lt_d9
      push_cast at this; linarith only [this, hl]
    have hu := ulp_abs (z := Real.log (-val y)) (by linarith only [l1] : Real.log (-val y) < 0).ne
    set l := Real.log (-val y)
    rw [abs_of_neg (by linarith only [l1] : l < 0)] at hu
    have t500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 70 := inv_pow_le (by norm_num)
    norm_num at k' hu t500 hn
    obtain ⟨mf, mv⟩ := mul_abs' c1 hy (by
      rw [c4, abs_le]; constructor <;> linarith only [k', h])
    rw [c4] at mv
    set m := val (f64w 0x3fe0000000000000 * y)
    set g := val (G (-y))
    have g1 := abs_le.1 gv
    have m1 := abs_le.1 mv
    norm_num at m1
    have rf : Fin64 (G (-y) + f64w 0x3fe0000000000000 * y) := add_fin gf mf (by
      rw [two_1023]
      refine le_trans (abs_le.2 ⟨?_, ?_⟩ : |g + m| ≤ 200) (by norm_num) <;>
        linarith only [g1.1, g1.2, m1.1, m1.2, l1, l2, hu, t500, k', h])
    have rv := roundAt_err (g + m)
    rw [← add_val rf, u_val] at rv
    have hb : |g + m| ≤ 200 := abs_le.2 ⟨by linarith only [g1.1, m1.1, l1, l2, hu, t500, k', h],
      by linarith only [g1.2, m1.2, l1, l2, hu, t500, k', h]⟩
    have hη : η ≤ 1 / 2 ^ 60 := by norm_num [η]
    refine ⟨rf, ?_⟩
    have n1 := abs_le.1 hn
    have r1 := abs_le.1 rv
    rw [abs_of_neg Fn, abs_le]
    norm_num at r1 hη ⊢
    constructor <;>
      linarith only [n1.1, n1.2, r1.1, r1.2, g1.1, g1.2, m1.1, m1.2, hu, hb, l1, l2, hη, t500, h, k']

end Mathri.Special.Exprel

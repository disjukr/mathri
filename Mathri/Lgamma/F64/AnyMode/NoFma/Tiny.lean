/-
`2^-1022 ≤ |x| < 2^-70`: the double-double of the body is within `2^-63` of `lgamma x`, relatively
(`ker_tiny`).
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.KerOK
import Mathri.Lgamma.F64.AnyMode.NoFma.LogDD
import Mathri.Real.GammaBounds
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Tgamma
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM f2sM_spec)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## `lgamma` at the two classes -/

/-- `|lgamma x + log |x|| ≤ 4|x|` for `0 < |x| ≤ 1/4`. -/
private theorem lgam_tiny {v : ℝ} (h0 : v ≠ 0) (h1 : |v| ≤ 1 / 4) :
    abs (Mathri.Lgamma.lgam v + Real.log (abs v)) ≤ 4 * abs v := by
  have a0 : 0 < |v| := abs_pos.2 h0
  have e : Real.Gamma v = Real.Gamma (1 + v) / v :=
    (eq_div_iff h0).2 (by rw [add_comm, Real.Gamma_add_one h0]; ring)
  have G : 1 - 2 * |v| ≤ Real.Gamma (1 + v) ∧ Real.Gamma (1 + v) ≤ 1 + 2 * |v| := by
    rcases lt_or_gt_of_ne h0 with n | p
    · rw [abs_of_neg n] at h1 ⊢
      obtain ⟨b1, b2⟩ := Mathri.Real.gamma_one_add_neg n (by linarith only [h1])
      exact ⟨by linarith only [b1, n], by linarith only [b2]⟩
    · rw [abs_of_pos p] at h1 ⊢
      obtain ⟨b1, b2⟩ := Mathri.Real.gamma_one_add_pos p h1
      exact ⟨b1, by linarith only [b2, p]⟩
  have gp : 0 < Real.Gamma (1 + v) := by linarith only [G.1, h1]
  have el : Mathri.Lgamma.lgam v = Real.log (Real.Gamma (1 + v)) - Real.log |v| := by
    unfold Mathri.Lgamma.lgam
    rw [e, abs_div, abs_of_pos gp, Real.log_div gp.ne' a0.ne']
  rw [el, sub_add_cancel]
  have up := Real.log_le_sub_one_of_pos gp
  have lo := Real.one_sub_inv_le_log_of_pos gp
  have q : -(4 * |v|) ≤ 1 - (Real.Gamma (1 + v))⁻¹ := by
    rw [show 1 - (Real.Gamma (1 + v))⁻¹ = (Real.Gamma (1 + v) - 1) / Real.Gamma (1 + v) by
      field_simp, le_div_iff₀ gp]
    have h2 : 1 / 2 ≤ Real.Gamma (1 + v) := by linarith only [G.1, h1]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * |v| by positivity)
    linarith only [this, G.1]
  rw [abs_le]
  exact ⟨by linarith only [lo, q], by linarith only [up, G.2, a0]⟩

theorem ker_tiny (m : Mode) {x : Binary64} (h : Tiny x) : KerOK m x := by
  obtain ⟨fx, lo, hi70⟩ := tiny_val h
  obtain ⟨fa, va⟩ := absx_spec fx
  have a0 : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) lo
  have v0 : val x ≠ 0 := abs_pos.1 a0
  have L : Real.log |val x| ≤ -48 := by
    have := Real.log_le_log a0 hi70
    rw [Real.log_zpow] at this
    have l2 := Real.log_two_gt_d9
    push_cast at this
    linarith only [this, l2]
  have La : 48 ≤ |Real.log (val (absx x))| := by
    rw [va]; exact le_trans (by linarith only [L]) (neg_le_abs _)
  obtain ⟨fH, fl, bl, dd, hs⟩ := log_dd m fa (by rw [va]; exact lo) La
  rw [va] at dd hs
  set h0 := lnaH m true P N (absx x) with hh0
  set l0 := lnaL m true P N (absx x) with hl0
  obtain ⟨g1, g2⟩ := lgam_tiny v0 (hi70.trans (by norm_num)) |> abs_le.1
  set Y := Mathri.Lgamma.lgam (val x) with hY
  set L' := Real.log |val x| with hL'
  have xs : 4 * |val x| ≤ 1 / 2 ^ 68 := by
    have := mul_le_mul_of_nonneg_left hi70 (show (0 : ℝ) ≤ 4 by norm_num)
    exact this.trans (by norm_num)
  have Y47 : 47 ≤ |Y| := by
    have : (1 : ℝ) / 2 ^ 68 ≤ 1 := by norm_num
    exact le_trans (by linarith only [g1, g2, L, xs, this]) (le_abs_self Y)
  have LY : |L'| ≤ |Y| + 1 / 2 ^ 68 := by
    have e : L' = (Y + L') - Y := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have : |Y + L'| ≤ 1 / 2 ^ 68 := (abs_le.2 ⟨g1, g2⟩).trans xs
    linarith only [this]
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 11 → |z| ≤ 2 ^ (1023 : ℤ) := fun h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 11 ≤ 2 ^ (11 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have z0 : Fin64 zero64 ∧ val zero64 = 0 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨f, by unfold zero64; rw [v]; norm_num⟩
  have logb : |L'| ≤ 1022 := by
    have l2 := Real.log_two_lt_d9
    have a := Real.log_le_log (two_zpow_pos _) lo
    rw [Real.log_zpow] at a
    push_cast at a
    rw [abs_le]
    constructor
    · linarith only [a, l2, hL']
    · linarith only [L, hL']
  have hb : |val h0| ≤ 1023 := by
    have a := abs_le_of_sub hs
    have n : (1 : ℝ) / 2 ^ 7 ≤ 1 := by norm_num
    linarith only [a, n, logb]
  have lb : |val l0| ≤ 1 := bl.trans (by norm_num)
  obtain ⟨fnh, vnh⟩ : Fin64 (ExecFloat.Binary.sub zero64 h0 m) ∧
      val (ExecFloat.Binary.sub zero64 h0 m) = -val h0 := by
    obtain ⟨f, v⟩ := subM_exact m z0.1 fH (by
        rw [z0.2, zero_sub, abs_neg]; exact big (hb.trans (by norm_num)))
      (by rw [z0.2, zero_sub]; exact onGrid_neg (onGrid_val fH))
    exact ⟨f, by rw [v, z0.2, zero_sub]⟩
  obtain ⟨fnl, vnl⟩ : Fin64 (ExecFloat.Binary.sub zero64 l0 m) ∧
      val (ExecFloat.Binary.sub zero64 l0 m) = -val l0 := by
    obtain ⟨f, v⟩ := subM_exact m z0.1 fl (by
        rw [z0.2, zero_sub, abs_neg]; exact big (lb.trans (by norm_num)))
      (by rw [z0.2, zero_sub]; exact onGrid_neg (onGrid_val fl))
    exact ⟨f, by rw [v, z0.2, zero_sub]⟩
  have h46 : 46 ≤ |val h0| := by
    have a := abs_sub_abs_le_abs_sub L' (val h0)
    rw [abs_sub_comm] at a
    have c : 48 ≤ |L'| := le_trans (by linarith only [L]) (neg_le_abs _)
    have n : (1 : ℝ) / 2 ^ 7 ≤ 1 := by norm_num
    linarith only [a, c, hs, n]
  have e1 := f2sM_spec m fnh fnl (by
      rw [vnh, abs_neg]; exact hb.trans (by norm_num))
    (by rw [vnh, vnl, abs_neg, abs_neg]; linarith only [lb, h46])
    (by rw [vnh, abs_neg]; exact le_trans (by norm_num) h46)
  obtain ⟨f1, f2, -, b2, b3⟩ := e1
  set r := f2sM m (ExecFloat.Binary.sub zero64 h0 m) (ExecFloat.Binary.sub zero64 l0 m) with hr
  rw [vnh, vnl] at b2 b3
  have sumY : |(-val h0 + -val l0) - Y| ≤ 1 / 2 ^ 63 + |Y| / 2 ^ 65 + 1 / 2 ^ 67 := by
    have e : (-val h0 + -val l0) - Y = -(val h0 + val l0 - L') - (Y + L') := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have c : |Y + L'| ≤ 1 / 2 ^ 68 := (abs_le.2 ⟨g1, g2⟩).trans xs
    have d : |L'| / 2 ^ 65 ≤ |Y| / 2 ^ 65 + 1 / 2 ^ 133 := by
      refine (div_le_div_of_nonneg_right LY (by positivity)).trans (le_of_eq ?_)
      ring
    have n : (1 : ℝ) / 2 ^ 133 + 1 / 2 ^ 68 ≤ 1 / 2 ^ 67 := by norm_num
    linarith only [dd, c, d, n]
  have sb : |-val h0 + -val l0| ≤ 2 * |Y| := by
    have a := abs_le_of_sub sumY
    have n : (1 : ℝ) / 2 ^ 63 + 1 / 2 ^ 67 ≤ 1 := by norm_num
    have d : |Y| / 2 ^ 65 ≤ |Y| / 2 := by
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [a, n, d, Y47]
  have one : Fin64 one64 ∧ val one64 = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by unfold one64; rw [v]; norm_num⟩
  have Yb : |Y| ≤ 1023 := by
    have a : |Y| ≤ |L'| + 1 / 2 ^ 68 := by
      have e : Y = (Y + L') - L' := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have : |Y + L'| ≤ 1 / 2 ^ 68 := (abs_le.2 ⟨g1, g2⟩).trans xs
      linarith only [this]
    have n : (1 : ℝ) / 2 ^ 68 ≤ 1 := by norm_num
    linarith only [a, n, logb]
  have mul1 : ∀ y : Binary64, Fin64 y → |val y| ≤ 2048 →
      Fin64 (ExecFloat.Binary.mul y one64 m) ∧ val (ExecFloat.Binary.mul y one64 m) = val y := by
    intro y fy by'
    obtain ⟨f, v⟩ := mulM_exact m fy one.1 (by
        rw [one.2, mul_one]; exact big (by'.trans (by norm_num)))
      (by rw [one.2, mul_one]; exact onGrid_val fy)
    exact ⟨f, by rw [v, one.2, mul_one]⟩
  have r2 : |val r.2| ≤ 1 / 4000 * |Y| := by
    refine b2.trans ?_
    have a := mul_le_mul_of_nonneg_left sb (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have n : (1 : ℝ) / 2 ^ 51 * (2 * |Y|) ≤ 1 / 8000 * |Y| := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have k : (1 : ℝ) / 2 ^ 998 ≤ 1 / 8000 := by norm_num
    linarith only [a, n, k, Y47]
  have rsum : |val r.1 + val r.2 - Y| ≤ 1 / 2 ^ 63 * |Y| := by
    have e : val r.1 + val r.2 - Y = (val r.1 + val r.2 - (-val h0 + -val l0)) +
        ((-val h0 + -val l0) - Y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := mul_le_mul_of_nonneg_left sb (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)
    have y0 := abs_nonneg Y
    have m1 := mul_le_mul_of_nonneg_left Y47
      (show (0 : ℝ) ≤ 1 / 2 ^ 63 - 1 / 2 ^ 65 - 1 / 2 ^ 102 by norm_num)
    have n : (1 : ℝ) / 2 ^ 999 + 1 / 2 ^ 63 + 1 / 2 ^ 67 ≤
        (1 / 2 ^ 63 - 1 / 2 ^ 65 - 1 / 2 ^ 102) * 47 := by norm_num
    linarith only [b3, sumY, a, m1, n]
  have r1b : |val r.1| ≤ 2048 := by
    have a := abs_le_of_sub rsum
    have c : |val r.2| ≤ 1 := by
      refine b2.trans ?_
      have := mul_le_mul_of_nonneg_left (sb.trans (mul_le_mul_of_nonneg_left Yb (by norm_num)))
        (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
      exact le_trans (add_le_add this le_rfl) (by norm_num)
    have d : |val r.1| ≤ |val r.1 + val r.2| + |val r.2| := by
      have := abs_sub (val r.1 + val r.2) (val r.2); rwa [add_sub_cancel_right] at this
    have f : (1 : ℝ) / 2 ^ 63 * |Y| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left Yb (show (0 : ℝ) ≤ 1 / 2 ^ 63 by positivity)
      exact this.trans (by norm_num)
    linarith only [a, c, d, f, Yb]
  have r2b : |val r.2| ≤ 2048 := by
    refine r2.trans ?_
    have := mul_le_mul_of_nonneg_left Yb (show (0 : ℝ) ≤ 1 / 4000 by positivity)
    exact this.trans (by norm_num)
  obtain ⟨g1f, g1v⟩ := mul1 r.1 f1 r1b
  obtain ⟨g2f, g2v⟩ := mul1 r.2 f2 r2b
  have en : endM m x = (ExecFloat.Binary.mul r.1 one64 m, ExecFloat.Binary.mul r.2 one64 m) := by
    have p : pairOf m x h0 l0 =
        (ExecFloat.Binary.sub zero64 h0 m, ExecFloat.Binary.sub zero64 l0 m, one64) := by
      unfold pairOf
      rw [ite_eq_left h]
    unfold endM endOf
    rw [← hh0, ← hl0, p]
  refine ⟨1 / 2 ^ 62, 1 / 2 ^ 63, by norm_num, ?_⟩
  rw [en]
  refine near_of g1f g2f (by rw [g1v, g2v]; exact rsum) (by rw [g2v]; exact r2)
    (le_trans (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by norm_num)) Y47)
    (Yb.trans (le_trans (by norm_num : (1023 : ℝ) ≤ 2 ^ (10 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))

end Mathri.Lgamma.F64.AnyMode.NoFma

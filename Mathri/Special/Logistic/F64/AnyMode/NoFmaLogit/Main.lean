/-
The arms of `Mathri.Special.Logistic.F64.AnyMode.ltF` on `0 < x < 1`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogitFn
public import Mathri.Special.Logistic.Spec
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.FastData
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Ends
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic
public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Series

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Exprel.F64.AnyMode Mathri.Log
  Mathri.Log.LFN Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **`|2x - 1| < 2^-14`**: `2u + 2u^3/3`. -/
theorem near_half {m : Mode} {x u : Binary64}
    (fx : Fin64 x) (fu : Fin64 u) (vu : val u = 2 * val x - 1) (hu : |val u| < 1 / 2 ^ 14) (ne : val x ≠ 1 / 2) :
    let r := ExecFloat.Binary.add (ExecFloat.Binary.add u u m) (ExecFloat.Binary.mul
      (ExecFloat.Binary.mul (ExecFloat.Binary.mul u u m) u m)
      (ExecFloat.Binary.ofNatBits wLg23) m) m
    Fin64 r ∧ |val r - logit (val x)| ≤ 4 * ulp (logit (val x)) := by
  intro r
  have gu := onGrid_val fu
  have u0 : val u ≠ 0 := by
    intro c; rw [c] at vu; exact ne (by linarith only [vu])
  have au : 0 < |val u| := abs_pos.2 u0
  have u1 : |val u| ≤ 1 := hu.le.trans (by norm_num)
  have ulo : 1 / 2 ^ 55 ≤ |val u| := by
    have x4 : 1 / 4 ≤ val x := by
      have := (abs_lt.1 hu).1
      have c : (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 := by norm_num
      linarith only [this, c, vu]
    have gx : IsMul (-55) (val x) := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val (x := x) fx) (-3) (by
        rw [abs_of_pos (by linarith only [x4]), show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num]
        linarith only [x4])
      exact ⟨n, by rw [hn]; norm_num⟩
    have m55 : IsMul (-55) (val u) := by
      obtain ⟨n, hn⟩ := gx
      refine ⟨2 * n - 2 ^ 55, ?_⟩
      rw [vu, hn]; push_cast
      rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by rw [zpow_neg, one_div]; norm_cast]
      ring
    rcases m55.ge with c | c
    · exact absurd c u0
    · rwa [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by rw [zpow_neg, one_div]; norm_cast] at c
  have one200 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have four200 : (4 : ℝ) ≤ 2 ^ 200 :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fh, vh⟩ := addM_exact m fu fu (by
    have := abs_add_le (val u) (val u)
    exact big1 (by linarith only [this, u1, four200]))
    (by rw [← two_mul]; exact onGrid_two_mul gu)
  obtain ⟨h, hh⟩ : ∃ v, v = ExecFloat.Binary.add u u m := ⟨_, rfl⟩
  rw [← hh] at fh vh
  -- `u²`, `u³`, `2u³/3`
  have rel : ∀ z : ℝ, 1 / 2 ^ 500 ≤ |z| → |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 := by
    intro z hz
    have := qm_rel m (z := z) (tiny_le hz)
    rwa [one_div_mul_eq_div] at this
  have step : ∀ z : ℝ, 1 / 2 ^ 500 ≤ |z| → ∀ w : ℝ, w = Model.roundAt fmt z m →
      |z| * (1 - 1 / 2 ^ 52) ≤ |w| ∧ |w| ≤ |z| * (1 + 1 / 2 ^ 52) := by
    intro z hz w hw
    have r := rel z hz
    rw [← hw] at r
    have a := abs_sub_abs_le_abs_sub w z
    have b := abs_sub_abs_le_abs_sub z w
    rw [abs_sub_comm] at b
    exact ⟨by linarith only [b, r], by linarith only [a, r]⟩
  have s2lo : 1 / 2 ^ 110 ≤ |val u * val u| := by
    rw [abs_mul]
    have := mul_le_mul ulo ulo (by positivity) (abs_nonneg _)
    refine le_trans (le_of_eq ?_) this
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have s2hi : |val u * val u| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul u1 u1 (abs_nonneg _) zero_le_one).trans (mul_one _).le
  obtain ⟨f2, v2⟩ := mulM_spec m fu fu (big1 (s2hi.trans one200))
  obtain ⟨p2, hp2⟩ : ∃ v, v = ExecFloat.Binary.mul u u m := ⟨_, rfl⟩
  rw [← hp2] at f2 v2
  have S2 := step _ ((tn (by norm_num)).trans s2lo) _ v2
  have p2b : |val p2| ≤ 2 := by
    have a := mul_le_mul_of_nonneg_right s2hi (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 52)
    have c : (1 : ℝ) * (1 + 1 / 2 ^ 52) ≤ 2 := by norm_num
    linarith only [S2.2, a, c]
  have s3hi : |val p2 * val u| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul p2b u1 (abs_nonneg _) (by norm_num)).trans (mul_one 2).le
  have s3lo : 1 / 2 ^ 500 ≤ |val p2 * val u| := by
    rw [abs_mul]
    have a : 1 / 2 ^ 111 ≤ |val p2| := by
      refine le_trans ?_ S2.1
      have b := mul_le_mul_of_nonneg_right s2lo (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 52)
      have c : (1 : ℝ) / 2 ^ 111 ≤ 1 / 2 ^ 110 * (1 - 1 / 2 ^ 52) := by norm_num
      linarith only [b, c]
    refine le_trans ?_ (mul_le_mul a ulo (by positivity) (abs_nonneg _))
    rw [div_mul_div_comm, one_mul, ← pow_add]
    exact tn (by norm_num)
  obtain ⟨f3, v3⟩ := mulM_spec m f2 fu (big1 (s3hi.trans (by linarith only [four200])))
  obtain ⟨p3, hp3⟩ : ∃ v, v = ExecFloat.Binary.mul p2 u m := ⟨_, rfl⟩
  rw [← hp3] at f3 v3
  obtain ⟨fk, vk⟩ := of_decodes (w := wLg23) (q := 6004799503160661 / 9007199254740992)
    (by decide +kernel)
  push_cast at vk
  have e3 : |val p3 - val u ^ 3| ≤ |val u| ^ 3 / 2 ^ 50 := by
    have a : |val p3 - val p2 * val u| ≤ |val p2 * val u| / 2 ^ 52 := by
      rw [v3]; exact rel _ s3lo
    have b : |val p2 - val u * val u| ≤ |val u * val u| / 2 ^ 52 := by
      rw [v2]; exact rel _ ((tn (by norm_num)).trans s2lo)
    have c : |val p2 * val u - val u ^ 3| ≤ |val u| ^ 3 / 2 ^ 52 := by
      rw [show val p2 * val u - val u ^ 3 = (val p2 - val u * val u) * val u by ring, abs_mul]
      refine (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans (le_of_eq ?_)
      rw [abs_mul]; ring
    have d : |val p2 * val u| ≤ |val u| ^ 3 * 2 := by
      rw [abs_mul]
      have e := mul_le_mul_of_nonneg_right S2.2 (abs_nonneg (val u))
      rw [abs_mul] at e
      have z : (0 : ℝ) ≤ |val u| ^ 3 := pow_nonneg (abs_nonneg _) 3
      have g := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) + 1 / 2 ^ 52 ≤ 2) z
      nlinarith only [e, g]
    have t := abs_sub_le (val p3) (val p2 * val u) (val u ^ 3)
    have z : (0 : ℝ) ≤ |val u| ^ 3 := pow_nonneg (abs_nonneg _) 3
    have g := mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 52 ≤ 1 / 2 ^ 50) z
    linarith only [a, c, d, t, g]
  have u3 : |val u| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) u1
  have p3b : |val p3| ≤ |val u| ^ 3 * 2 := by
    have a := abs_add_le (val u ^ 3) (val p3 - val u ^ 3)
    rw [add_sub_cancel, abs_pow] at a
    have z : (0 : ℝ) ≤ |val u| ^ 3 := pow_nonneg (abs_nonneg _) 3
    have g : |val u| ^ 3 / 2 ^ 50 ≤ |val u| ^ 3 := div_le_self z (one_le_pow₀ (by norm_num))
    linarith only [a, e3, g]
  have kb : |val (ExecFloat.Binary.ofNatBits wLg23 : Binary64)| ≤ 1 := by
    rw [vk, abs_of_pos (by norm_num)]; norm_num
  have s4hi : |val p3 * val (ExecFloat.Binary.ofNatBits wLg23 : Binary64)| ≤ |val u| ^ 3 * 2 := by
    rw [abs_mul]
    exact (mul_le_mul p3b kb (abs_nonneg _) (by positivity)).trans (mul_one _).le
  obtain ⟨f4, v4⟩ := mulM_spec m f3 fk (big1 (s4hi.trans (by linarith only [u3, four200])))
  obtain ⟨l, hl⟩ : ∃ v, v = ExecFloat.Binary.mul p3 (ExecFloat.Binary.ofNatBits wLg23) m := ⟨_, rfl⟩
  rw [← hl] at f4 v4
  have e4 : |val l - 2 * val u ^ 3 / 3| ≤ |val u| ^ 3 / 2 ^ 49 := by
    have z : (0 : ℝ) ≤ |val u| ^ 3 := pow_nonneg (abs_nonneg _) 3
    have a : |val l - val p3 * val (ExecFloat.Binary.ofNatBits wLg23 : Binary64)| ≤
        |val u| ^ 3 * 2 / 2 ^ 52 + 1 / 2 ^ 1000 := by
      rw [v4]
      refine (qm_err m _).trans ?_
      have := mul_le_mul_of_nonneg_left s4hi (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [this]
    have b : |val p3 * val (ExecFloat.Binary.ofNatBits wLg23 : Binary64) - 2 * val u ^ 3 / 3| ≤
        |val u| ^ 3 / 2 ^ 50 + |val u| ^ 3 / 2 ^ 52 := by
      rw [vk, show val p3 * (6004799503160661 / 9007199254740992) - 2 * val u ^ 3 / 3 =
        (val p3 - val u ^ 3) * (6004799503160661 / 9007199254740992) -
          val u ^ 3 * (2 / 3 - 6004799503160661 / 9007199254740992) by ring]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine (mul_le_mul e3 (show |(6004799503160661 / 9007199254740992 : ℝ)| ≤ 1 by
          rw [abs_of_pos (by norm_num)]; norm_num) (abs_nonneg _) (by positivity)).trans
          (mul_one _).le
      · rw [abs_mul, abs_pow]
        refine (mul_le_mul_of_nonneg_left (show |(2 / 3 - 6004799503160661 / 9007199254740992 : ℝ)| ≤
          1 / 2 ^ 52 by rw [abs_le]; constructor <;> norm_num) z).trans (le_of_eq (mul_one_div _ _))
    have t := abs_sub_le (val l) (val p3 * val (ExecFloat.Binary.ofNatBits wLg23 : Binary64))
      (2 * val u ^ 3 / 3)
    have tiny : (1 : ℝ) / 2 ^ 1000 ≤ |val u| ^ 3 / 2 ^ 60 := by
      have c := pow_le_pow_left₀ (by positivity) ulo 3
      refine le_trans ?_ (div_le_div_of_nonneg_right c (by positivity))
      rw [div_pow, one_pow, ← pow_mul, div_div, ← pow_add]
      exact tn (by norm_num)
    have g := mul_le_mul_of_nonneg_left
      (by norm_num : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 60 + 1 / 2 ^ 50 + 1 / 2 ^ 52 ≤ 1 / 2 ^ 49) z
    linarith only [a, b, t, tiny, g]
  have l1 : |val l| ≤ 2 := by
    have z : (0 : ℝ) ≤ |val u| ^ 3 := pow_nonneg (abs_nonneg _) 3
    have a := abs_add_le (2 * val u ^ 3 / 3) (val l - 2 * val u ^ 3 / 3)
    rw [add_sub_cancel, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at a
    have g : |val u| ^ 3 / 2 ^ 49 ≤ |val u| ^ 3 := div_le_self z (one_le_pow₀ (by norm_num))
    linarith only [a, e4, g, u3]
  obtain ⟨fr, vr⟩ := addM_spec m fh f4 (by
    have a := abs_add_le (val h) (val l)
    have b := abs_add_le (val u) (val u)
    rw [← vh] at b
    exact big1 (by linarith only [a, b, l1, u1, four200]))
  have er : r = ExecFloat.Binary.add h l m := by rw [hl, hp3, hp2, hh]
  rw [← er] at fr vr
  refine ⟨fr, ?_⟩
  rw [vr, vh, ← two_mul]
  have x0 : 0 < val x ∧ val x < 1 := by
    have := abs_lt.1 hu
    have c : (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 := by norm_num
    exact ⟨by linarith only [this.1, c, vu], by linarith only [this.2, c, vu]⟩
  have lu := logit_u x0.1 x0.2
  rw [← vu] at lu
  have ev : logit (val x) = Real.log (1 + val u) - Real.log (1 - val u) := by
    have a : (1 : ℝ) + val u = 2 * val x := by rw [vu]; ring
    have b : (1 : ℝ) - val u = 2 * (1 - val x) := by rw [vu]; ring
    have c : 1 - val x ≠ 0 := by linarith only [x0.2]
    unfold logit
    rw [a, b, Real.log_mul (by norm_num) x0.1.ne', Real.log_mul (by norm_num) c,
      Real.log_div x0.1.ne' c]
    ring
  have S := atanh_series (u := val u) (hu.le.trans (by norm_num))
  rw [← ev] at S
  refine round4 m (tiny_le (le_trans (le_trans (tn (by norm_num)) ulo) lu)) ?_
  have e : 2 * val u + val l - logit (val x) =
      (val l - 2 * val u ^ 3 / 3) - (logit (val x) - (2 * val u + 2 * val u ^ 3 / 3)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have u2 : |val u| ^ 2 ≤ 1 / 2 ^ 28 := by
    have := mul_le_mul hu.le hu.le (abs_nonneg _) (by positivity)
    rw [sq]; exact this.trans (by norm_num)
  have a5 : 4 * |val u| ^ 5 ≤ |val u| / 2 ^ 53 := by
    have u4 : |val u| ^ 4 ≤ 1 / 2 ^ 56 := by
      have := mul_le_mul u2 u2 (by positivity) (by positivity)
      rw [← pow_add] at this
      exact this.trans (by norm_num)
    have := mul_le_mul_of_nonneg_left u4 (by positivity : (0 : ℝ) ≤ 4 * |val u|)
    have c : (4 : ℝ) * (1 / 2 ^ 56) ≤ 1 / 2 ^ 53 := by norm_num
    have d := mul_le_mul_of_nonneg_left c au.le
    have e : 4 * |val u| ^ 5 = 4 * |val u| * |val u| ^ 4 := by ring
    linarith only [this, d, e]
  have a3 : |val u| ^ 3 / 2 ^ 49 ≤ |val u| / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left u2 au.le
    have c : (1 : ℝ) / 2 ^ 28 / 2 ^ 49 ≤ 1 / 2 ^ 53 := by norm_num
    have d := mul_le_mul_of_nonneg_left c au.le
    have e : |val u| ^ 3 = |val u| * |val u| ^ 2 := by ring
    have g := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 49)
    rw [← e] at g
    linarith only [g, d]
  have f : |val u| / 2 ^ 53 + |val u| / 2 ^ 53 = |val u| / 2 ^ 52 := by ring
  have g := div_le_div_of_nonneg_right lu (by positivity : (0 : ℝ) ≤ 2 ^ 52)
  linarith only [e4, S, a5, a3, f, g]

/-- **Below `2^-400`** `logit x` is `log x` to within its ulp. -/
theorem tiny_end {x : ℝ} (h0 : 0 < x) (ht : x < 1 / 2 ^ 400) {z : ℝ}
    (h : |z - Real.log x| ≤ ulp (Real.log x)) : |z - logit x| ≤ 4 * ulp (logit x) := by
  have c : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 := by
    have := tn (a := 1) (b := 400) (by norm_num)
    rwa [pow_one] at this
  have x2 : x < 1 / 2 := lt_of_lt_of_le ht c
  have x1 : 0 < 1 - x := by linarith only [x2]
  have e : logit x = Real.log x - Real.log (1 - x) := by
    unfold logit; rw [Real.log_div h0.ne' x1.ne']
  have l1 : -Real.log (1 - x) ≤ 2 * x := by
    have := Real.one_sub_inv_le_log_of_pos x1
    have b : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ x1]
      have := mul_nonneg h0.le (show 0 ≤ 1 - 2 * x by linarith only [x2])
      nlinarith only [this]
    linarith only [this, b]
  have l0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos x1.le (by linarith only [h0])
  have lx : Real.log x ≤ -100 := by
    have a := Real.log_le_log h0 ht.le
    rw [one_div, Real.log_inv, Real.log_pow] at a
    have := Real.log_two_gt_d9
    push_cast at a
    linarith only [a, this]
  have va : 50 ≤ |logit x| := by
    rw [e, abs_of_neg (by linarith only [lx, l1, x2])]
    linarith only [lx, l1, x2]
  have lv : |Real.log x| ≤ |logit x * 2 ^ (1 : ℤ)| := by
    rw [zpow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_neg (by linarith only [lx]), e, abs_of_neg (by linarith only [lx, l1, x2])]
    linarith only [lx, l1, x2]
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have b1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |logit x| := low.trans (le_trans (by norm_num) va)
  have b2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |logit x * 2 ^ (1 : ℤ)| := by
    rw [zpow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [low, va]
  have u1 : ulp (Real.log x) ≤ 2 * ulp (logit x) := by
    have a : ulp (Real.log x) ≤ ulp (logit x * 2 ^ (1 : ℤ)) := Model.ulpAt_mono fmt lv
    rw [ulp_mul_two_zpow 1 b1 b2, zpow_one] at a
    linarith only [a]
  have u2 : 2 * x ≤ ulp (logit x) := by
    have a := ulp_low' (logit x)
    have b : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 53 := tn (by norm_num)
    have d : (1 : ℝ) / 2 ^ 53 * 50 ≤ 1 / 2 ^ 53 * |logit x| :=
      mul_le_mul_of_nonneg_left va (by positivity)
    linarith only [a, b, d, ht]
  have t := abs_sub_le z (Real.log x) (logit x)
  have t2 : |Real.log x - logit x| ≤ 2 * x := by
    rw [e, show Real.log x - (Real.log x - Real.log (1 - x)) = Real.log (1 - x) by ring,
      abs_of_nonpos l0]
    exact l1
  have up : 0 ≤ ulp (logit x) := (two_zpow_pos (-1074)).le.trans (ulp64_ge_min _)
  linarith only [t, t2, h, u1, u2, up]

end Mathri.Special.Logistic.F64.AnyMode

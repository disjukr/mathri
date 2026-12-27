/-
The residual of the square root of `sqrt1pm1`.
-/
module

public import Mathri.Special.Exprel.F64.AnyMode.NoFmaFn
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.ModeOut
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic
  Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000


/-- The residual `r` of the root: `t + et - s^2` to `2^-75 s^2`. -/
theorem residual (m : Mode) {t et s : Binary64} (ft : Fin64 t) (fet : Fin64 et) (fs : Fin64 s)
    {y w q : ℝ} (w0 : 0 < w) (ww : w * w = y) (q0 : 0 < q) (qq : q * q = val t)
    (sq : |val s - q| ≤ q / 2 ^ 52) (sw' : -(w / 2 ^ 10) ≤ val s - w ∧ val s - w ≤ w / 2 ^ 10)
    (s0 : 0 < val s) (slo : 1 / 2 ^ 27 ≤ val s) (shi : val s < 2 ^ 53)
    (hs : |val t + val et - y| ≤ y / 2 ^ 100) (he : |val et| ≤ y / 2 ^ 50) :
    let sh := hi s 27
    let sl := ExecFloat.Binary.sub s sh m
    let r := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub t (ExecFloat.Binary.mul sh sh m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.add sh sh m) sl m) m)
      (ExecFloat.Binary.mul sl sl m) m) et m
    Fin64 r ∧ |val r - (y - val s * val s)| ≤ val s * val s / 2 ^ 75 := by
  intro sh sl r
  -- the split
  have b200 : (2 : ℝ) ^ 120 ≤ 2 ^ 200 := by norm_num
  have S2 : val s * val s ≤ 2 ^ 106 := by
    have := mul_le_mul shi.le shi.le s0.le (by positivity)
    exact this.trans (by norm_num)
  have c106 : (2 : ℝ) ^ 106 * 8 ≤ 2 ^ 120 := by norm_num
  obtain ⟨fsh, ⟨M, ex, hM, hMb, -⟩, gl, bl, bh⟩ := hi_spec fs (.inr (by
    rw [abs_of_pos s0]
    refine le_trans ?_ slo
    rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))) 27 (by norm_num)
  change Fin64 sh at fsh
  change val sh = _ at hM
  change OnGrid (val s - val sh) at gl
  change |val s - val sh| ≤ _ at bl
  change |val sh| ≤ _ at bh
  rw [abs_of_pos s0] at bl bh
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at bl
  have p25 : (1 : ℝ) / 2 ^ 25 * val s = val s / 2 ^ 25 := by ring
  rw [p25] at bl
  have bl' := abs_le.1 (bl.trans (div_le_div_of_nonneg_left s0.le (by norm_num)
    (by norm_num : (2 : ℝ) ≤ 2 ^ 25)))
  have hlo : val s / 2 ≤ val sh := by linarith only [bl'.2]
  have h0 : 0 < val sh := by linarith only [hlo, s0]
  have hle : val sh ≤ val s := (le_abs_self _).trans bh
  obtain ⟨fsl, vsl⟩ := subM_exact m fs fsh (by
    exact big_le (bl.trans ((div_le_self s0.le (by norm_num)).trans
      (shi.le.trans (by norm_num))))) gl
  change Fin64 sl at fsl; change val sl = val s - val sh at vsl
  -- `p1 = sh * sh`, exact
  have gp1 : OnGrid (val sh * val sh) := by
    have tl : (2 : ℝ) ^ (-500 : ℤ) ≤ |val sh| := by
      rw [abs_of_pos h0]
      refine le_trans ?_ hlo
      refine le_trans ?_ (div_le_div_of_nonneg_right slo (by norm_num))
      rw [div_div, show (1 : ℝ) / (2 ^ 27 * 2) = 2 ^ (-28 : ℤ) by
        rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hM' : |M| < 2 ^ 26 := by simpa using hMb
    exact onGrid_mul_split hM hM (hM'.trans (by norm_num)) hM' tl tl
  have hh : val sh * val sh ≤ val s * val s := mul_le_mul hle hle h0.le s0.le
  obtain ⟨f1, v1⟩ := mulM_exact m fsh fsh (by
    rw [abs_of_pos (mul_pos h0 h0)]; exact big_le (by linarith only [hh, S2, c106, b200])) gp1
  obtain ⟨p1, hp1⟩ : ∃ v, v = ExecFloat.Binary.mul sh sh m := ⟨_, rfl⟩
  rw [← hp1] at f1 v1
  -- `d1 = t - p1`, exact
  have tq : |val t - val s * val s| ≤ val s * val s / 2 ^ 49 := by
    have e : val t - val s * val s = (q - val s) * (q + val s) := by rw [← qq]; ring
    have h1 : |q - val s| ≤ q / 2 ^ 52 := by rw [abs_sub_comm]; exact sq
    have h2 := abs_le.1 (h1.trans (div_le_div_of_nonneg_left q0.le (by norm_num)
      (by norm_num : (4 : ℝ) ≤ 2 ^ 52)))
    have h3 : q ≤ 4 / 3 * val s := by linarith only [h2.2]
    have h4 : q / 2 ^ 52 ≤ (4 / 3 * val s) / 2 ^ 52 := div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : q + val s ≤ 7 / 3 * val s := by linarith only [h3]
    rw [e, abs_mul, abs_of_pos (by linarith only [q0, s0] : 0 < q + val s)]
    refine (mul_le_mul (h1.trans h4) h5 (by linarith only [q0, s0]) (by positivity)).trans ?_
    have : (4 : ℝ) / 3 / 2 ^ 52 * (7 / 3) ≤ 1 / 2 ^ 49 := by norm_num
    have := mul_le_mul_of_nonneg_right this (mul_pos s0 s0).le
    linarith only [this]
  have tq' := abs_le.1 (tq.trans (div_le_div_of_nonneg_left (mul_pos s0 s0).le (by norm_num)
    (by norm_num : (2 ^ 10 : ℝ) ≤ 2 ^ 49)))
  have hh2 : val s * val s * (1 - 1 / 2 ^ 20) ≤ val sh * val sh := by
    have h1 : val s * (1 - 1 / 2 ^ 25) ≤ val sh := by
      have := (abs_le.1 bl).2
      linarith only [this]
    have c : (0 : ℝ) ≤ 1 - 1 / 2 ^ 25 := by norm_num
    have := mul_le_mul h1 h1 (mul_nonneg s0.le c) h0.le
    have c2 : (1 : ℝ) - 1 / 2 ^ 20 ≤ (1 - 1 / 2 ^ 25) * (1 - 1 / 2 ^ 25) := by norm_num
    have := mul_le_mul_of_nonneg_left c2 (mul_pos s0 s0).le
    linarith only [this, ‹val s * (1 - 1 / 2 ^ 25) * (val s * (1 - 1 / 2 ^ 25)) ≤ val sh * val sh›]
  have ss0 := mul_pos s0 s0
  have gd1 : OnGrid (val t - val p1) := by
    rw [v1, ← sterbenz (onGrid_val ft) gp1 (by
      have c : (1 : ℝ) + 1 / 2 ^ 10 ≤ 2 * (1 - 1 / 2 ^ 20) := by norm_num
      have := mul_le_mul_of_nonneg_left c ss0.le
      linarith only [this, tq'.2, hh2]) (by
      have c : (1 : ℝ) ≤ 2 * (1 - 1 / 2 ^ 10) := by norm_num
      have := mul_le_mul_of_nonneg_left c ss0.le
      linarith only [this, tq'.1, hh])]
    exact onGrid_roundAt _
  have bd1 : |val t - val p1| ≤ val s * val s / 2 ^ 23 := by
    rw [v1, abs_le]
    have c : (1 : ℝ) / 2 ^ 10 ≤ 1 := by norm_num
    have c1 : (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 24 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 23 := by norm_num
    have m1 := mul_le_mul_of_nonneg_left c1 ss0.le
    have t2 := abs_le.1 tq
    have h2 : val s * val s * (1 - 1 / 2 ^ 24) ≤ val sh * val sh := by
      have h1 : val s * (1 - 1 / 2 ^ 25) ≤ val sh := by
        have := (abs_le.1 bl).2
        linarith only [this]
      have c : (0 : ℝ) ≤ 1 - 1 / 2 ^ 25 := by norm_num
      have a := mul_le_mul h1 h1 (mul_nonneg s0.le c) h0.le
      have c2 : (1 : ℝ) - 1 / 2 ^ 24 ≤ (1 - 1 / 2 ^ 25) * (1 - 1 / 2 ^ 25) := by norm_num
      have := mul_le_mul_of_nonneg_left c2 ss0.le
      linarith only [this, a]
    have z : (0 : ℝ) ≤ val s * val s * (1 / 2 ^ 49) := mul_nonneg ss0.le (by positivity)
    exact ⟨by linarith only [t2.1, hh, m1, z], by linarith only [t2.2, h2, m1, z]⟩
  have small : ∀ k : ℕ, val s * val s / 2 ^ k ≤ val s * val s := fun k =>
    div_le_self ss0.le (one_le_pow₀ (by norm_num))
  have c106' : val s * val s * 8 ≤ 2 ^ (1023 : ℤ) := big_le (by linarith only [S2, c106, b200])
  obtain ⟨fd1, vd1⟩ := subM_exact m ft f1 (bd1.trans ((small _).trans (by linarith only [c106', ss0])))
    gd1
  obtain ⟨d1, hd1⟩ : ∃ v, v = ExecFloat.Binary.sub t p1 m := ⟨_, rfl⟩
  rw [← hd1] at fd1 vd1
  -- `sh + sh`
  obtain ⟨fh2, vh2⟩ := addM_exact m fsh fsh (by
    rw [abs_of_pos (by linarith only [h0] : 0 < val sh + val sh)]
    exact big_le (by linarith only [hle, shi, (by norm_num : (2 : ℝ) ^ 53 * 2 ≤ 2 ^ 200)]))
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fsh))
  obtain ⟨h2, hh2d⟩ : ∃ v, v = ExecFloat.Binary.add sh sh m := ⟨_, rfl⟩
  rw [← hh2d] at fh2 vh2
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ val s * val s / 2 ^ 200 := by
    have a := mul_le_mul slo slo (by positivity) s0.le
    refine le_trans ?_ (div_le_div_of_nonneg_right a (by positivity))
    rw [div_mul_div_comm, one_mul, ← pow_add, div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have pm : |val h2 * val sl| ≤ val s * val s / 2 ^ 24 := by
    rw [vh2, vsl, abs_mul, abs_of_pos (by linarith only [h0] : 0 < val sh + val sh)]
    refine (mul_le_mul (show val sh + val sh ≤ 2 * val s by linarith only [hle]) bl (abs_nonneg _)
      (by linarith only [s0])).trans (le_of_eq ?_)
    ring
  obtain ⟨f2, v2⟩ := mulM_spec m fh2 fsl (pm.trans ((small _).trans (by linarith only [c106', ss0])))
  obtain ⟨p2, hp2⟩ : ∃ v, v = ExecFloat.Binary.mul h2 sl m := ⟨_, rfl⟩
  rw [← hp2] at f2 v2
  have e2 : |val p2 - val h2 * val sl| ≤ val s * val s / 2 ^ 75 - val s * val s / 2 ^ 85 := by
    rw [v2]
    refine (qm_err m _).trans ?_
    have a := mul_le_mul_of_nonneg_left pm (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 24) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 75 - 1 / 2 ^ 85 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a, this, tiny]
  -- the three last subtractions
  have step : ∀ z B : ℝ, |z| ≤ B → B ≤ val s * val s / 2 ^ 40 →
      |Model.roundAt fmt z m - z| ≤ val s * val s / 2 ^ 91 := by
    intro z B hz hB
    refine (qm_err m z).trans ?_
    have a := mul_le_mul_of_nonneg_left (hz.trans hB) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 40) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 91 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a, this, tiny]
  have id1 : val d1 - val h2 * val sl = (val t - val s * val s) + val sl * val sl := by
    rw [vd1, v1, vh2, vsl]; ring
  have bsl : val sl * val sl ≤ val s * val s / 2 ^ 50 := by
    have a : |val sl| ≤ val s / 2 ^ 25 := by rw [vsl]; exact bl
    have := mul_le_mul a a (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at this
    refine this.trans (le_of_eq ?_); ring
  have bsl0 := mul_self_nonneg (val sl)
  have z2 : |val d1 - val p2| ≤ val s * val s / 2 ^ 47 := by
    have e : val d1 - val p2 = (val d1 - val h2 * val sl) - (val p2 - val h2 * val sl) := by ring
    rw [e, id1]
    refine (abs_sub _ _).trans ?_
    have a := abs_add_le (val t - val s * val s) (val sl * val sl)
    rw [abs_of_nonneg bsl0] at a
    have c : (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 50 + (1 / 2 ^ 75 - 1 / 2 ^ 85) ≤ 1 / 2 ^ 47 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a, this, tq, bsl, e2]
  have c40 : ∀ k : ℕ, 40 ≤ k → val s * val s / 2 ^ k ≤ val s * val s / 2 ^ 40 := fun k hk =>
    div_le_div_of_nonneg_left ss0.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  obtain ⟨fd2, vd2⟩ := subM_spec m fd1 f2 (z2.trans ((small _).trans (by linarith only [c106', ss0])))
  obtain ⟨d2, hd2⟩ : ∃ v, v = ExecFloat.Binary.sub d1 p2 m := ⟨_, rfl⟩
  rw [← hd2] at fd2 vd2
  have e3 : |val d2 - (val d1 - val p2)| ≤ val s * val s / 2 ^ 91 := by
    rw [vd2]; exact step _ _ z2 (c40 _ (by norm_num))
  have psl : |val sl * val sl| ≤ val s * val s / 2 ^ 50 := by rw [abs_of_nonneg bsl0]; exact bsl
  obtain ⟨f3, v3⟩ := mulM_spec m fsl fsl (psl.trans ((small _).trans (by linarith only [c106', ss0])))
  obtain ⟨p3, hp3⟩ : ∃ v, v = ExecFloat.Binary.mul sl sl m := ⟨_, rfl⟩
  rw [← hp3] at f3 v3
  have e4 : |val p3 - val sl * val sl| ≤ val s * val s / 2 ^ 91 := by
    rw [v3]; exact step _ _ psl (c40 _ (by norm_num))
  have z4 : |val d2 - val p3| ≤ val s * val s / 2 ^ 47 := by
    have e : val d2 - val p3 = (val t - val s * val s) - (val p2 - val h2 * val sl) +
        (val d2 - (val d1 - val p2)) - (val p3 - val sl * val sl) := by
      linear_combination id1
    rw [e]
    refine (abs_sub _ _).trans ?_
    have a := abs_add_le (val t - val s * val s - (val p2 - val h2 * val sl))
      (val d2 - (val d1 - val p2))
    have b := abs_sub (val t - val s * val s) (val p2 - val h2 * val sl)
    have c : (1 : ℝ) / 2 ^ 49 + (1 / 2 ^ 75 - 1 / 2 ^ 85) + 1 / 2 ^ 91 + 1 / 2 ^ 91 ≤ 1 / 2 ^ 47 := by
      norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a, b, this, tq, e2, e3, e4]
  obtain ⟨fd3, vd3⟩ := subM_spec m fd2 f3 (z4.trans ((small _).trans (by linarith only [c106', ss0])))
  obtain ⟨d3, hd3⟩ : ∃ v, v = ExecFloat.Binary.sub d2 p3 m := ⟨_, rfl⟩
  rw [← hd3] at fd3 vd3
  have e5 : |val d3 - (val d2 - val p3)| ≤ val s * val s / 2 ^ 91 := by
    rw [vd3]; exact step _ _ z4 (c40 _ (by norm_num))
  have yss : y ≤ val s * val s * (1 + 1 / 2 ^ 8) := by
    have h1 : w * (1 - 1 / 2 ^ 10) ≤ val s := by linarith only [sw'.1]
    have c : (0 : ℝ) ≤ 1 - 1 / 2 ^ 10 := by norm_num
    have a := mul_le_mul h1 h1 (mul_nonneg w0.le c) s0.le
    have c2 : (1 : ℝ) ≤ (1 - 1 / 2 ^ 10) * (1 - 1 / 2 ^ 10) * (1 + 1 / 2 ^ 8) := by norm_num
    have a2 := mul_le_mul_of_nonneg_left c2 (mul_pos w0 w0).le
    have a3 := mul_le_mul_of_nonneg_right a (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 8)
    linarith only [a2, a3, ww]
  have bet : |val et| ≤ val s * val s / 2 ^ 47 := by
    have c : (1 + 1 / 2 ^ 8 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 47 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    have a : y / 2 ^ 50 ≤ val s * val s * (1 + 1 / 2 ^ 8) / 2 ^ 50 :=
      div_le_div_of_nonneg_right yss (by positivity)
    linarith only [a, this, he]
  have z6 : |val d3 + val et| ≤ val s * val s / 2 ^ 45 := by
    have a := abs_add_le (val d3) (val et)
    have b : |val d3| ≤ |val d2 - val p3| + |val d3 - (val d2 - val p3)| := by
      have := abs_add_le (val d2 - val p3) (val d3 - (val d2 - val p3))
      rwa [add_sub_cancel] at this
    have c : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 91 + 1 / 2 ^ 47 ≤ 1 / 2 ^ 45 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a, b, this, z4, e5, bet]
  obtain ⟨fr, vr⟩ := addM_spec m fd3 fet (z6.trans ((small _).trans (by linarith only [c106', ss0])))
  have er : r = ExecFloat.Binary.add d3 et m := by rw [hd3, hd2, hd1, hp3, hp2, hh2d, hp1]
  rw [← er] at fr vr
  have e6 : |val r - (val d3 + val et)| ≤ val s * val s / 2 ^ 91 := by
    rw [vr]; exact step _ _ z6 (c40 _ (by norm_num))
  have rr : |val r - (y - val s * val s)| ≤ val s * val s / 2 ^ 75 := by
    have e : val r - (y - val s * val s) = (val r - (val d3 + val et)) + (val d3 - (val d2 - val p3)) +
        (val d2 - (val d1 - val p2)) - (val p3 - val sl * val sl) - (val p2 - val h2 * val sl) +
        (val t + val et - y) := by
      linear_combination id1
    rw [e]
    have a1 := abs_add_le (val r - (val d3 + val et) + (val d3 - (val d2 - val p3)) +
      (val d2 - (val d1 - val p2)) - (val p3 - val sl * val sl) - (val p2 - val h2 * val sl))
      (val t + val et - y)
    have a2 := abs_sub (val r - (val d3 + val et) + (val d3 - (val d2 - val p3)) +
      (val d2 - (val d1 - val p2)) - (val p3 - val sl * val sl)) (val p2 - val h2 * val sl)
    have a3 := abs_sub (val r - (val d3 + val et) + (val d3 - (val d2 - val p3)) +
      (val d2 - (val d1 - val p2))) (val p3 - val sl * val sl)
    have a4 := abs_add_le (val r - (val d3 + val et) + (val d3 - (val d2 - val p3)))
      (val d2 - (val d1 - val p2))
    have a5 := abs_add_le (val r - (val d3 + val et)) (val d3 - (val d2 - val p3))
    have h100 : |val t + val et - y| ≤ val s * val s / 2 ^ 99 := by
      refine hs.trans ?_
      have c : (1 + 1 / 2 ^ 8 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 99 := by norm_num
      have := mul_le_mul_of_nonneg_left c ss0.le
      have a : y / 2 ^ 100 ≤ val s * val s * (1 + 1 / 2 ^ 8) / 2 ^ 100 :=
        div_le_div_of_nonneg_right yss (by positivity)
      linarith only [a, this]
    have c : (4 : ℝ) / 2 ^ 91 + (1 / 2 ^ 75 - 1 / 2 ^ 85) + 1 / 2 ^ 99 ≤ 1 / 2 ^ 75 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a1, a2, a3, a4, a5, e2, e3, e4, e5, e6, h100, this]
  exact ⟨fr, rr⟩

end Mathri.Special.Exprel.F64.AnyMode

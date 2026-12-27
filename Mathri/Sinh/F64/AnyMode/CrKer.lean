/-
`two_ker`: what the middle paths of `Mathri.Sinh.chaCR` and `Mathri.Sinh.shaCR` need of the kernels
on `a` and `-a` for `2^-11 ≤ a ≤ 22`, with `D` and `N = th2·D` exact.
-/
module

public import Mathri.Sinh.F64.AnyMode.CoshPath
public import Mathri.Sinh.F64.AnyMode.CoshCrFn
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer)
open Mathri.Expm1 (zwF zw_spec mul_powW powW powW_spec isRound_fin)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- The kernels on `a` and `-a`, `D = 2^(ie2 - ie)` and `N = th2·D`, exact. -/
theorem two_ker {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {a : Binary64} (ha : Fin64 a)
    (h1 : 1 / 2 ^ 11 ≤ val a) (h2 : val a ≤ 22) {k k2 : Binary64 × Binary64 × BitVec 64}
    (ek : acKer E m a = k) (ek2 : acKer E m (-a) = k2) :
    ∃ (ie : ℤ) (A B : ℝ),
      (k.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ -2 ≤ ie ∧ ie ≤ 1012 ∧
      Fin64 k.1 ∧ Fin64 k.2.1 ∧ Fin64 k2.2.1 ∧
      1 ≤ val k.1 ∧ val k.1 ≤ 2 ∧ 1 ≤ val k2.1 ∧ val k2.1 ≤ 2 ∧
      |val k.2.1| ≤ val k.1 / 2 ^ 12 ∧ |val k2.2.1| ≤ val k2.1 / 2 ^ 12 ∧
      |val k.1 + val k.2.1 - A| ≤ 13 * val k.1 / 2 ^ 65 ∧
      |val k2.1 + val k2.2.1 - B| ≤ 13 * val k2.1 / 2 ^ 65 ∧
      Fin64 (chaD k.2.2 k2.2.2) ∧ 0 < val (chaD k.2.2 k2.2.2) ∧
      val (chaD k.2.2 k2.2.2) ≤ 2 ∧ 1 / 2 ≤ A ∧ A ≤ 3 ∧ 0 ≤ B ∧ B ≤ 3 ∧
      Fin64 (ExecFloat.Binary.mul k2.1 (chaD k.2.2 k2.2.2) m) ∧
      val (ExecFloat.Binary.mul k2.1 (chaD k.2.2 k2.2.2) m) = val k2.1 * val (chaD k.2.2 k2.2.2) ∧
      val k2.1 * val (chaD k.2.2 k2.2.2) ≤ val k.1 ∧
      (A + B * val (chaD k.2.2 k2.2.2)) * 2 ^ (ie - 1) = Real.cosh (val a) ∧
      (A + B * -val (chaD k.2.2 k2.2.2)) * 2 ^ (ie - 1) = Real.sinh (val a) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have fn := neg_fin ha
  have vn : val (-a) = -val a := val_neg ha
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKer hI m ha (by rw [abs_of_pos ha0]; linarith only [h2])
  obtain ⟨ie2, hsc2, fth2, ffl2, u1, u2, hfl2, hB⟩ :=
    chaKer hI m fn (by rw [vn, abs_neg, abs_of_pos ha0]; linarith only [h2])
  rw [vn] at hB
  rw [ek] at hsc fth ffl t1 t2 hfl hA
  rw [ek2] at hsc2 fth2 ffl2 u1 u2 hfl2 hB
  obtain ⟨th, fl, sb⟩ := k
  obtain ⟨th2, fl2, sb2⟩ := k2
  dsimp only at *
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie2) with hBd
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  obtain ⟨Br1, Br2⟩ := ker_range u1 u2 hfl2 hB
  obtain ⟨ie1, ie1'⟩ := ie_range ha0.le (by linarith only [h2]) Ar1 Ar2
  -- `B·2^(ie2 - ie) = e^-a·2^-ie`, `A = that·e^(2a)`
  have hP : B * 2 ^ (ie2 - ie) = Real.exp (-val a) * 2 ^ (-ie) := by
    rw [hBd, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hPA : Real.exp (-val a) * 2 ^ (-ie) * Real.exp (2 * val a) = A := by
    rw [hAd, mul_comm (Real.exp (-val a)), mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨k1, k2⟩ := chaK_range h2 Ar1 Ar2 Br1 Br2 hP hPA ha0.le
  obtain ⟨fD, vD⟩ := chaD_spec hsc hsc2 (by omega) k2
  set D := chaD sb sb2
  have hD0 : 0 < val D := by rw [vD]; positivity
  have hAB : (1 + 1 / 2 ^ 10) * (B * val D) ≤ A := by
    rw [vD, hP, ← hPA]
    have := Real.add_one_le_exp (2 * val a)
    have hq : (0 : ℝ) ≤ Real.exp (-val a) * 2 ^ (-ie) := by positivity
    have := mul_le_mul_of_nonneg_left (show 1 + 1 / 2 ^ 10 ≤ Real.exp (2 * val a) by
      linarith only [this, h1]) hq
    linarith only [this]
  have hNth := cha_order t1 u1 hfl hfl2 hA hB hD0 hAB
  have hD2 : val D ≤ 2 := by
    have := mul_le_mul_of_nonneg_right u1 hD0.le; linarith only [this, hNth, t2]
  -- `N = th2·D`, exact
  have hth2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2| :=
    by rw [abs_of_pos (by linarith only [u1])]; exact le_trans (by norm_num) u1
  have hN1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2 * 2 ^ (ie2 - ie)| := by
    rw [abs_of_pos (by positivity)]
    have : (2 : ℝ) ^ (-67 : ℤ) ≤ 2 ^ (ie2 - ie) := zpow_le_zpow_right₀ (by norm_num) k1
    have := mul_le_mul u1 this (by norm_num) (by linarith only [u1])
    exact le_trans (by norm_num) this
  obtain ⟨fN, vN⟩ := mulM_spec m fth2 fD (by
    rw [abs_mul, abs_of_pos (by linarith only [u1]), abs_of_pos hD0]
    exact le_trans (mul_le_mul u2 hD2 hD0.le (by norm_num)) (by norm_num))
  rw [vD, roundAtM_mul_two_zpow m (ie2 - ie) hth2 hN1, roundAtM_of_onGrid m (onGrid_val fth2),
    ← vD] at vN
  set N := ExecFloat.Binary.mul th2 D m
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := by rw [vN]; exact hNth
  refine ⟨ie, A, B, hsc, ie1, ie1', fth, ffl, ffl2, t1, t2, u1, u2, hfl, hfl2, hA, hB, fD, hD0,
    hD2, Ar1, Ar2, by positivity, Br2, fN, by rw [vN], hNth, ?_, ?_⟩
  · rw [vD, hP, hAd, cosh_scale]
  · rw [mul_neg, ← sub_eq_add_neg, vD, hP, hAd, Real.sinh_eq, ← sub_mul, mul_assoc,
      ← zpow_add₀ (by norm_num), show -ie + (ie - 1) = (-1 : ℤ) by ring, zpow_neg_one]
    ring

end Mathri.Sinh

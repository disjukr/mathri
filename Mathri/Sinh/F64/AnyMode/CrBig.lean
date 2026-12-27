/-
`big_ker`: the kernel on `22 < a < 708`, where `e^-a` is negligible in `cosh a` and `sinh a`.
-/
module

public import Mathri.Sinh.F64.AnyMode.CrKer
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

/-- The kernel on `22 < a < 708`. -/
theorem big_ker {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {a : Binary64} (ha : Fin64 a) (h1 : 22 < val a)
    (h2 : val a < 708) {k : Binary64 × Binary64 × BitVec 64} (ek : acKer E m a = k) :
    ∃ (ie : ℤ) (A B : ℝ),
      (k.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ -2 ≤ ie ∧ ie ≤ 1021 ∧
      Fin64 k.1 ∧ Fin64 k.2.1 ∧ 1 ≤ val k.1 ∧ val k.1 ≤ 2 ∧ |val k.2.1| ≤ val k.1 / 2 ^ 12 ∧
      |val k.1 + val k.2.1 - (A + B)| ≤ 5 / 4 * val k.1 / 2 ^ 61 ∧
      |val k.1 + val k.2.1 - (A - B)| ≤ 5 / 4 * val k.1 / 2 ^ 61 ∧
      1 / 8 ≤ A - B ∧ 1 / 8 ≤ A + B ∧
      (A + B) * 2 ^ (ie - 1) = Real.cosh (val a) ∧
      (A - B) * 2 ^ (ie - 1) = Real.sinh (val a) := by
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKer hI m ha (by rw [abs_of_pos (by linarith only [h1])]; exact h2)
  rw [ek] at hsc fth ffl t1 t2 hfl hA
  have hp : (0 : ℝ) < 2 ^ (-ie) := by positivity
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie) with hBd
  have hB0 : 0 ≤ B := by positivity
  have h63 : (2 : ℝ) ^ 63 ≤ Real.exp (2 * val a) := by
    rw [two_pow_exp]; exact Real.exp_le_exp.2 (by push_cast; linarith only [log2_lt', h1])
  have hBA : B ≤ A / 2 ^ 63 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : Real.exp (val a) = Real.exp (-val a) * Real.exp (2 * val a) := by
      rw [← Real.exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left h63 (Real.exp_pos (-val a)).le
    rw [← e] at this
    have := mul_le_mul_of_nonneg_right this hp.le
    rw [hAd, hBd]; linarith only [this]
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  have hAa := abs_le.1 hA
  have hfla := abs_le.1 hfl
  have A34 : 3 / 4 ≤ A := by linarith only [hAa.2, hfla.1, t1, t2]
  have Aup : A ≤ 101 / 100 * val k.1 := by linarith only [hAa.1, hfla.2, t1]
  have B1 : B ≤ 102 / 100 * val k.1 / 2 ^ 63 := by linarith only [hBA, Aup, t1]
  have e2 : (2 : ℝ) ^ ie * 2 ^ (-ie) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have eA : A * 2 ^ ie = Real.exp (val a) := by
    rw [hAd, mul_assoc, mul_comm (2 ^ (-ie) : ℝ), e2, mul_one]
  have hie : (0 : ℝ) < 2 ^ ie := by positivity
  have ie1 : -2 ≤ ie := by
    by_contra hc
    have : (2 : ℝ) ^ ie ≤ 2 ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul Ar2 this hie.le (by norm_num)
    rw [eA] at h3
    have := Real.one_le_exp (show 0 ≤ val a by linarith only [h1])
    norm_num at h3; linarith only [h3, this]
  have ie2 : ie ≤ 1021 := by
    by_contra hc
    have : (2 : ℝ) ^ (1022 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul A34 this (by positivity) (le_trans (by norm_num) A34)
    rw [eA] at h3
    have h4 : Real.exp (val a) < 3 * 2 ^ (1020 : ℕ) := by
      have e708 : Real.exp 708 = Real.exp 707 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h707 : Real.exp 707 ≤ 2 ^ (1020 : ℕ) := by
        rw [two_pow_exp]
        exact Real.exp_le_exp.2 (by push_cast; linarith only [Real.log_two_gt_d9])
      have h1e : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      refine (Real.exp_lt_exp.2 h2).trans_le ?_
      rw [e708, mul_comm 3]
      exact mul_le_mul h707 h1e.le (Real.exp_pos _).le (by positivity)
    have e : (3 : ℝ) / 4 * 2 ^ (1022 : ℤ) = 3 * 2 ^ (1020 : ℕ) := by
      rw [show (1022 : ℤ) = ((1020 : ℕ) : ℤ) + 2 by norm_num, zpow_add₀ (by norm_num),
        zpow_natCast]
      ring
    rw [e] at h3
    exact absurd (h4.trans_le h3) (lt_irrefl _)
  have hB' : B ≤ 1 / 2 ^ 60 := by linarith only [B1, t2]
  have hsum : ∀ σ : ℝ, |σ * B| = B → |val k.1 + val k.2.1 - (A + σ * B)| ≤
      5 / 4 * val k.1 / 2 ^ 61 := by
    intro σ h
    have e : val k.1 + val k.2.1 - (A + σ * B) = (val k.1 + val k.2.1 - A) - σ * B := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [h]
    linarith only [hA, B1, t1]
  have p1 := hsum 1 (by rw [one_mul, abs_of_nonneg hB0])
  have p2 := hsum (-1) (by rw [neg_one_mul, abs_neg, abs_of_nonneg hB0])
  rw [one_mul] at p1
  rw [neg_one_mul, ← sub_eq_add_neg] at p2
  refine ⟨ie, A, B, hsc, ie1, ie2, fth, ffl, t1, t2, hfl, p1, p2,
    by linarith only [A34, hB'], by linarith only [A34, hB0], ?_, ?_⟩
  · rw [hAd, hBd, cosh_scale]
  · rw [hAd, hBd, Real.sinh_eq, ← sub_mul, mul_assoc, ← zpow_add₀ (by norm_num),
      show -ie + (ie - 1) = (-1 : ℤ) by ring, zpow_neg_one]
    ring

end Mathri.Sinh

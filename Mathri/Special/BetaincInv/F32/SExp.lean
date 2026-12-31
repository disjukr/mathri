/-
`expsF` of the small form: `e^x = 2^k·e^r`, `k` the integer nearest to `x/log 2` and `e^r` by a polynomial of degree 6 that is within
`2^-28` of it in proportion (`pol_near`, 35 cells): `expsF T` is within `2^-27` of `e^T`, for `|T| ≤ 4` (`exps_near`).
-/
module

public import Mathri.Special.BetaincInv.F32.SFn
import Mathri.Exp.F64.Red
import Mathri.Real.Exp2
import Mathri.Real.ErfcxTay
import Mathri.Special.GammaInc.Words
import Mathri.Special.BetaincReg.F32.MaAb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg.F32
open Mathri.Erf (dq)

/-- Taylor's polynomial, and the program's less it. -/
private def eT : List ℚ := [1, 1, 1 / 2, 1 / 6, 1 / 24, 1 / 120, 1 / 720, 1 / 5040, 1 / 40320, 1 / 362880]
private def eE : List ℚ := padd (wEx.map dq) (psmul (-1) eT)

private theorem cells : ∀ i : ℕ, i < 35 → pabs (pshift eE (-(35 / 100) + (2 * i + 1) / 100)) (1 / 100) + (35 / 100) ^ 10 / 3628800 * 2 ≤
    1 / 2 ^ 28 * (1 + (-(35 / 100) + 2 * i / 100)) := by decide +kernel

private theorem tay {r : ℝ} (h : |r| < 35 / 100) : |Real.exp r - pv eT r| ≤ (35 / 100) ^ 10 / 3628800 * 2 := by
  have t := abs_exp_sub_sum_le r 10
  have e : ∑ k ∈ Finset.range 10, r ^ k / (k.factorial : ℝ) = pv eT r := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, eT, pv]; push_cast; ring
  rw [e, show Nat.factorial 10 = 3628800 from rfl] at t
  refine t.trans ?_
  have e2 : Real.exp |r| ≤ 2 := by
    have := Real.add_one_le_exp (-|r|)
    rw [Real.exp_neg] at this
    have p : (1 / 2 : ℝ) ≤ (Real.exp |r|)⁻¹ := by linarith only [this, h]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at p; norm_num at p; exact p
  refine mul_le_mul ?_ e2 (Real.exp_pos _).le (by positivity)
  push_cast
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) h.le 10) (by norm_num)

private theorem pol_near {r : ℝ} (h : |r| < 35 / 100) : |pv (wEx.map dq) r - Real.exp r| ≤ 1 / 2 ^ 28 * Real.exp r := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have t2 := tay h
  set i := ⌊(r + 35 / 100) * 50⌋₊ with hi
  have i1 : (i : ℝ) ≤ (r + 35 / 100) * 50 := Nat.floor_le (by linarith only [h1])
  have i2 : (r + 35 / 100) * 50 < i + 1 := Nat.lt_floor_add_one _
  have i3 : i < 35 := by
    have : (i : ℝ) < 35 := by linarith only [i1, h2]
    exact_mod_cast this
  have c := (Rat.cast_le (K := ℝ)).2 (cells i i3)
  have s : |r - ((-(35 / 100) + (2 * i + 1) / 100 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; constructor <;> linarith only [i1, i2]
  have k := abs_pv_le s (pshift eE (-(35 / 100) + (2 * i + 1) / 100))
  rw [pv_pshift, add_sub_cancel] at k
  have e : pv eE r = pv (wEx.map dq) r - pv eT r := by rw [eE, pv_padd, pv_psmul]; push_cast; ring
  rw [e] at k
  have ex := Real.add_one_le_exp r
  have a := abs_sub_le (pv (wEx.map dq) r) (pv eT r) (Real.exp r)
  rw [abs_sub_comm (pv eT r)] at a
  generalize pabs (pshift eE (-(35 / 100) + (2 * i + 1) / 100)) (1 / 100) = q at *
  push_cast at c
  generalize pv eT r = v at *
  linarith only [c, k, a, t2, ex, i1]

private theorem ex_ok : ∀ i < 7, decodes (wEx.getD i 0) (dq (wEx.getD i 0)) = true ∧ |dq (wEx.getD i 0)| ≤ 101 / 100 ∧ (2 ≤ i → |dq (wEx.getD i 0)| ≤ 1 / 2) ∧
    (4 ≤ i → |dq (wEx.getD i 0)| ≤ 1 / 16) := by decide +kernel

private theorem pw_ok : ∀ j < 13, decodes ((j + 1017) * 2 ^ 52) (2 ^ j / 2 ^ 6) = true := by decide +kernel

private theorem mc {y : ℝ} (h0 : 1 / 2 ^ 20 ≤ y) (h1 : y ≤ 2 ^ 20) : Mid y := mid_of (by norm_num) h0 h1

/-- The polynomial in binary64. -/
private theorem pol_fl {R : Binary64} (fR : Fin64 R) (h : |val R| ≤ 1 / 2) :
    Ab 40 ((c64 (wEx.getD 0 0) + c64 (wEx.getD 1 0) * R) + (R * R) * ((c64 (wEx.getD 2 0) + c64 (wEx.getD 3 0) * R) +
      (R * R) * ((c64 (wEx.getD 4 0) + c64 (wEx.getD 5 0) * R) + (R * R) * c64 (wEx.getD 6 0)))) (pv (wEx.map dq) (val R)) 4 := by
  have c : ∀ i < 7, ∀ b : ℝ, |(dq (wEx.getD i 0) : ℝ)| ≤ b → Ab 0 (c64 (wEx.getD i 0)) (dq (wEx.getD i 0)) b := fun i hi b hb => by
    obtain ⟨f, v⟩ := of_decodes (ex_ok i hi).1
    have := Ab.exact f (b := b) (by rw [v]; exact hb) 0
    rwa [v] at this
  have b0 : ∀ i < 7, |(dq (wEx.getD i 0) : ℝ)| ≤ 2 := fun i hi => by
    have := (Rat.cast_le (K := ℝ)).2 (ex_ok i hi).2.1; push_cast at this; linarith only [this]
  have b1 : ∀ i < 7, 2 ≤ i → |(dq (wEx.getD i 0) : ℝ)| ≤ 1 / 2 := fun i hi h2 => by
    have := (Rat.cast_le (K := ℝ)).2 ((ex_ok i hi).2.2.1 h2); push_cast at this; exact this
  have aR := Ab.exact fR h 0
  have R2 := aR.mul aR (mc (by norm_num) (by norm_num)) (by norm_num)
  have P1 := (c 1 (by norm_num) 2 (b0 1 (by norm_num))).mul aR (mc (by norm_num) (by norm_num)) (by norm_num)
  have Q1 := ((c 0 (by norm_num) 2 (b0 0 (by norm_num))).mono (m := 1) (by norm_num) le_rfl).addK (K := 1) (e := 3) P1 (mc (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add (b0 0 (by norm_num)) P1.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have P2 := (c 3 (by norm_num) _ (b1 3 (by norm_num) (by norm_num))).mul aR (mc (by norm_num) (by norm_num)) (by norm_num)
  have Q2 := ((c 2 (by norm_num) _ (b1 2 (by norm_num) (by norm_num))).mono (m := 1) (by norm_num) le_rfl).addK (K := 1) (e := 1) P2 (mc (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add (b1 2 (by norm_num) (by norm_num)) P2.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have P3 := (c 5 (by norm_num) _ (b1 5 (by norm_num) (by norm_num))).mul aR (mc (by norm_num) (by norm_num)) (by norm_num)
  have Q3 := ((c 4 (by norm_num) _ (b1 4 (by norm_num) (by norm_num))).mono (m := 1) (by norm_num) le_rfl).addK (K := 1) (e := 1) P3 (mc (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add (b1 4 (by norm_num) (by norm_num)) P3.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have P4 := R2.mul (c 6 (by norm_num) _ (b1 6 (by norm_num) (by norm_num))) (mc (by norm_num) (by norm_num)) (by norm_num)
  have Q4 := Q3.addK (K := 1) (e := 2) (P4.mono (m := 2) (by norm_num) le_rfl) (mc (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add Q3.2.1 P4.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have P5 := R2.mul Q4 (mc (by norm_num) (by norm_num)) (by norm_num)
  have Q5 := (Q2.mono (m := 5) (by norm_num) le_rfl).addK (K := 1) (e := 2) P5 (mc (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add Q2.2.1 P5.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have P6 := R2.mul Q5 (mc (by norm_num) (by norm_num)) (by norm_num)
  have Q6 := (Q1.mono (m := 8) (by norm_num) le_rfl).addK (K := 1) (e := 4) P6 (mc (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add Q1.2.1 P6.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have e : pv (wEx.map dq) (val R) = ((dq (wEx.getD 0 0) : ℝ) + dq (wEx.getD 1 0) * val R) + (val R * val R) * ((dq (wEx.getD 2 0) + dq (wEx.getD 3 0) * val R) +
      (val R * val R) * ((dq (wEx.getD 4 0) + dq (wEx.getD 5 0) * val R) + (val R * val R) * dq (wEx.getD 6 0))) := by
    simp only [wEx, List.map_cons, List.map_nil, pv, List.getD_cons_zero, List.getD_cons_succ]; ring
  rw [e]
  exact Q6.mono (by norm_num) le_rfl

/-- The constants. -/
private theorem il2_ok : decodes wIL2 (dq wIL2) = true ∧ |dq wIL2| ≤ 3 / 2 ∧ 1 - 1 / 2 ^ 45 ≤ dq wIL2 * ln2Lo ∧ dq wIL2 * ln2Hi ≤ 1 + 1 / 2 ^ 45 ∧ 0 < dq wIL2 ∧
    decodes wLn2 (dq wLn2) = true ∧ ln2Hi - 1 / 2 ^ 53 ≤ dq wLn2 ∧ dq wLn2 ≤ ln2Lo + 1 / 2 ^ 53 := by decide +kernel

private theorem word_ok {W : ℕ} {k : ℤ} (h1 : -6 ≤ k) (h2 : k ≤ 6) (hW : (W : ℤ) % 4503599627370496 = 2251799813685248 + k) :
    ((BitVec.ofNat 64 W + 1023#64) <<< 52).toNat = ((k + 6).toNat + 1017) * 2 ^ 52 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **`e^x`.** -/
theorem exps_near {T : Binary64} (fT : Fin64 T) (hT : |val T| ≤ 4) :
    Fin64 (expsF T) ∧ |val (expsF T) - Real.exp (val T)| ≤ 1 / 2 ^ 27 * Real.exp (val T) := by
  obtain ⟨c1, c2, c3, c4, c0, c5, c6, c7⟩ := il2_ok
  obtain ⟨fC, vC⟩ := of_decodes c1
  obtain ⟨fL, vL⟩ := of_decodes c5
  obtain ⟨m1, m2⟩ := ln2_mem
  have r2 := (Rat.cast_le (K := ℝ)).2 c2
  have r3 := (Rat.cast_le (K := ℝ)).2 c3
  have r4 := (Rat.cast_le (K := ℝ)).2 c4
  have r6 := (Rat.cast_le (K := ℝ)).2 c6
  have r7 := (Rat.cast_le (K := ℝ)).2 c7
  have r0 : (0 : ℝ) < dq wIL2 := by exact_mod_cast c0
  push_cast at r2 r3 r4 r6 r7
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  set X := val T with hX
  set C : ℝ := ((dq wIL2 : ℚ) : ℝ) with hC
  have CL : |C * Real.log 2 - 1| ≤ 1 / 2 ^ 45 := by
    have a1 := mul_le_mul_of_nonneg_left m1 r0.le
    have a2 := mul_le_mul_of_nonneg_left m2 r0.le
    rw [abs_le]; constructor <;> linarith only [a1, a2, r3, r4]
  have LL : |val (c64 wLn2) - Real.log 2| ≤ 1 / 2 ^ 53 := by rw [vL, abs_le]; constructor <;> linarith only [m1, m2, r6, r7]
  obtain ⟨k, -, k2, fK, vK, kw⟩ := Mathri.Exp.ef64_s (X := X) (C := C) fT fC rfl vC (hT.trans (by norm_num)) (r2.trans (by norm_num))
  change Fin64 (T * c64 wIL2 + c64 wSh - c64 wSh) at fK
  change val (T * c64 wIL2 + c64 wSh - c64 wSh) = k at vK
  change (ExecFloat.Binary.toNatBits (T * c64 wIL2 + c64 wSh) : ℤ) % 4503599627370496 = 2251799813685248 + k at kw
  have XC : |X * C| ≤ 6 := by rw [abs_mul]; exact (mul_le_mul hT r2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have kk : |(k : ℝ)| < 7 := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) (X * C); norm_num at k2; linarith only [this, k2, XC]
  have k7 : |k| < 7 := by rw [← Int.cast_abs] at kk; exact_mod_cast kk
  obtain ⟨k3, k4⟩ := abs_lt.1 k7
  -- the reduced argument
  set r := X - k * Real.log 2 with hr
  have hr1 : |r| ≤ 3467 / 10000 := by
    have e : r = (X * C - k) * Real.log 2 - X * (C * Real.log 2 - 1) := by rw [hr]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2), abs_sub_comm]
    have a1 := mul_le_mul k2 l2.le (by linarith only [l1]) (by norm_num)
    have a2 := mul_le_mul hT CL (abs_nonneg _) (by norm_num)
    norm_num at a1 a2 ⊢; linarith only [a1, a2]
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have kl : |k * val (c64 wLn2) - k * Real.log 2| ≤ 7 / 2 ^ 53 := by
    rw [← mul_sub, abs_mul]; exact (mul_le_mul kk.le LL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have kl2 : |k * Real.log 2| ≤ 5 := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
    exact (mul_le_mul kk.le l2.le (by linarith only [l1]) (by norm_num)).trans (by norm_num)
  have fP := mul_fin fK fL (by
    rw [vK]; have := abs_sub_abs_le_abs_sub (k * val (c64 wLn2)) (k * Real.log 2)
    exact le_trans (by linarith only [this, kl, kl2, (by norm_num : (7 : ℝ) / 2 ^ 53 ≤ 1), (by norm_num : (6 : ℝ) ≤ 2 ^ 20)]) big)
  have eP := roff kl
  rw [← vK, ← mul_val fP, vK] at eP
  have eP2 : |val ((T * c64 wIL2 + c64 wSh - c64 wSh) * c64 wLn2) - k * Real.log 2| ≤ 13 / 2 ^ 53 := by
    refine eP.trans ?_; generalize |(k : ℝ) * Real.log 2| = z at kl2 ⊢; norm_num at t1 ⊢; linarith only [kl2, t1]
  have eR0 : |X - val ((T * c64 wIL2 + c64 wSh - c64 wSh) * c64 wLn2) - r| ≤ 13 / 2 ^ 53 := by
    rw [hr, sub_sub_sub_cancel_left, abs_sub_comm]; exact eP2
  have fR := sub_fin fT fP (by
    have := abs_sub_abs_le_abs_sub (X - val ((T * c64 wIL2 + c64 wSh - c64 wSh) * c64 wLn2)) r
    refine le_trans ?_ big; norm_num at eR0 ⊢; linarith only [this, eR0, hr1])
  have eR := roff eR0
  rw [hX, ← sub_val fR] at eR
  set R := T - (T * c64 wIL2 + c64 wSh - c64 wSh) * c64 wLn2 with hRd
  have eR2 : |val R - r| ≤ 1 / 2 ^ 49 := by refine eR.trans ?_; norm_num at t1 ⊢; linarith only [hr1, t1]
  have R1 : |val R| < 35 / 100 := by
    have := abs_sub_abs_le_abs_sub (val R) r; norm_num at eR2; linarith only [this, eR2, hr1]
  -- the polynomial
  have P := pol_fl fR (by linarith only [R1])
  set PP := (c64 (wEx.getD 0 0) + c64 (wEx.getD 1 0) * R) + (R * R) * ((c64 (wEx.getD 2 0) + c64 (wEx.getD 3 0) * R) +
      (R * R) * ((c64 (wEx.getD 4 0) + c64 (wEx.getD 5 0) * R) + (R * R) * c64 (wEx.getD 6 0))) with hPP
  have N := pol_near R1
  have er : 65 / 100 ≤ Real.exp r ∧ Real.exp r ≤ 8 / 5 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hr1
    have b1 := Real.add_one_le_exp r
    have b2 := Real.add_one_le_exp (-r)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at b2
    refine ⟨by linarith only [a1, b1], ?_⟩
    by_contra h
    rw [not_le] at h
    have := mul_lt_mul_of_pos_left h (by linarith only [a2] : 0 < -r + 1)
    linarith only [this, b2, a2]
  have eRr : |Real.exp (val R) - Real.exp r| ≤ 1 / 2 ^ 48 * Real.exp r := by
    have e : Real.exp (val R) - Real.exp r = (Real.exp (val R - r) - 1) * Real.exp r := by rw [sub_mul, ← Real.exp_add]; simp
    rw [e, abs_mul, abs_of_pos (Real.exp_pos r)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos r).le
    have := Real.abs_exp_sub_one_le (x := val R - r) (eR2.trans (by norm_num))
    refine this.trans ?_; norm_num at eR2 ⊢; linarith only [eR2]
  have E1 : |val PP - Real.exp r| ≤ 11 / 10 / 2 ^ 28 * Real.exp r := by
    have a1 := P.2.2
    have a2 := abs_sub_le (val PP) (pv (wEx.map dq) (val R)) (Real.exp r)
    have a3 := abs_sub_le (pv (wEx.map dq) (val R)) (Real.exp (val R)) (Real.exp r)
    have a4 := (abs_le.1 eRr).2
    norm_num at a1 N eRr a4 ⊢
    linarith only [a1, a2, a3, a4, N, eRr, er.1]
  -- the word of `2^k`
  have wd := word_ok (W := ExecFloat.Binary.toNatBits (T * c64 wIL2 + c64 wSh)) (by omega) (by omega) kw
  have k13 : (k + 6).toNat < 13 := by omega
  have k06 : 0 ≤ k + 6 := by omega
  clear kw
  obtain ⟨fW, vW⟩ := of_decodes (pw_ok (k + 6).toNat k13)
  rw [← wd] at fW vW
  have v2 : ((2 ^ (k + 6).toNat / 2 ^ 6 : ℚ) : ℝ) = Real.exp (k * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_intCast]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg k06, zpow_add₀ (by norm_num)]; norm_num
  rw [v2] at vW
  have eX : Real.exp X = Real.exp r * Real.exp (k * Real.log 2) := by
    have e : r + k * Real.log 2 = X := sub_add_cancel X _
    rw [← Real.exp_add, e]
  have p2 : Real.exp (k * Real.log 2) ≤ 2 ^ 8 := by
    have : k * Real.log 2 ≤ Real.log 2 * 8 := by linarith only [(abs_le.1 kl2).2, l1]
    refine (Real.exp_le_exp.2 this).trans ?_
    rw [Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
  have p1 : 1 / 2 ^ 8 ≤ Real.exp (k * Real.log 2) := by
    have : -(Real.log 2 * 8) ≤ k * Real.log 2 := by linarith only [(abs_le.1 kl2).1, l1]
    refine le_trans ?_ (Real.exp_le_exp.2 this)
    rw [Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
  set p := Real.exp (k * Real.log 2) with hp
  have p0 : 0 < p := Real.exp_pos _
  set WW := (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (T * c64 wIL2 + c64 wSh)) + 1023#64) <<< 52).toNat : Binary64) with hWW
  have eE : |val PP * val WW - Real.exp X| ≤ 11 / 10 / 2 ^ 28 * Real.exp X := by
    rw [vW, eX, ← sub_mul, abs_mul, abs_of_pos p0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right E1 p0.le
  have X1 : 1 / 2 ^ 9 ≤ Real.exp X := by
    rw [eX]; exact le_trans (by norm_num) (mul_le_mul er.1 p1 (by positivity) (by linarith only [er.1]))
  have X2 : Real.exp X ≤ 2 ^ 9 := by
    rw [eX]; exact (mul_le_mul er.2 p2 p0.le (by norm_num)).trans (by norm_num)
  have eF := roff eE
  have fF := mul_fin P.1 fW (by
    have := abs_sub_abs_le_abs_sub (val PP * val WW) (Real.exp X)
    rw [abs_of_pos (Real.exp_pos X)] at this
    have q := mul_le_mul_of_nonneg_right (by norm_num : (11 / 10 / 2 ^ 28 : ℝ) ≤ 1) (Real.exp_pos X).le
    exact le_trans (by linarith only [this, eE, X2, q, (by norm_num : (2 : ℝ) * 2 ^ 9 ≤ 2 ^ 20)]) big)
  rw [← mul_val fF, abs_of_pos (Real.exp_pos X)] at eF
  refine ⟨fF, eF.trans ?_⟩
  norm_num at t1 X1 ⊢; linarith only [t1, X1]

end Mathri.Special.BetaincInv.F32

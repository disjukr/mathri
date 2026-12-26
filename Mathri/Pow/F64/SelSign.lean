/-
The sign of `pown`, put into `T` and into the value of the select, instead of into the result: with the sign
word `sg` of `x^n` (`0` or the sign bit), `T` is `±T` and `+∞` or `+0` is `±∞` or `±0`. Round-to-nearest is
odd, so `fma(-T, q, -T) = -fma(T, q, T)` bit for bit where the value is not `0`: the program gives the word
that a xor of `sg` into the result of the unsigned one would give, without leaving the floating-point
registers.

`selRunS` is `Mathri.Pow.F64.Sel.selRun` in this form.
-/
module

public import Mathri.Pow.F64.SelKer
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Negation
import Mathri.Pow.F64.CR.FastKer
import Mathri.F64.Ovf
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Exp2 (wSH44)
open Mathri.Pow.F64.Fs (P0 fsExp fsT)
open Mathri.Pow.F64.Lite

set_option exponentiation.threshold 2000

/-- The word of `v` xor `sg`. -/
def xorV (sg : BitVec 64) (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (sg ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat

/-- `0` or the sign bit. -/
def IsSign (sg : BitVec 64) : Prop := sg = 0#64 ∨ sg = 0x8000000000000000#64

theorem xorV_zero (v : Binary64) : xorV 0#64 v = v := by
  unfold xorV
  rw [BitVec.zero_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v),
    ExecFloat.Binary.ofNatBits_toNatBits]

theorem xorV_neg (v : Binary64) : xorV 0x8000000000000000#64 v = -v := by
  unfold xorV
  rw [BitVec.xor_comm, sp64_xor_neg]

/-- `+∞` or `+0` by the sign of `t`, then the sign `sg`. -/
def satS (sg : BitVec 64) (t : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) >>> 63) - 1#64 &&&
    0x7ff0000000000000#64) ^^^ sg).toNat

/-- **`±T + (±T)·q`** is `±(T + T·q)`, where that is finite and not `0`. -/
theorem ma_xor (nf : Bool) {sg : BitVec 64} (hs : IsSign sg) {T q : Binary64} (f : Fin64 (ma nf T q T))
    (n0 : val (ma nf T q T) ≠ 0) : ma nf (xorV sg T) q (xorV sg T) = xorV sg (ma nf T q T) := by
  rcases hs with rfl | rfl
  · rw [xorV_zero, xorV_zero]
  rw [xorV_neg, xorV_neg]
  have r0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have ne : ∀ x : Binary64, val x ≠ 0 → val x = val x := fun _ _ => rfl
  cases nf
  · change Fin64 (ExecFloat.Binary.fma T q T) at f
    change val (ExecFloat.Binary.fma T q T) ≠ 0 at n0
    change ExecFloat.Binary.fma (-T) q (-T) = -(ExecFloat.Binary.fma T q T)
    have fs : Fin64 T ∧ Fin64 q := by
      unfold Fin64 ExecFloat.Binary.isFinite at f ⊢
      rw [ExecFloat.Binary.toModel_fma] at f
      have := Model.isFinite_of_isFinite_fma fmt_ieee f
      exact ⟨this.1, this.2.1⟩
    have nz : val T * val q + val T ≠ 0 := fun h => n0 (by rw [fma_val f, h, r0])
    apply ExecFloat.Binary.toModel_inj.1
    rw [ExecFloat.Binary.toModel_fma, ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg,
      ExecFloat.Binary.toModel_fma]
    exact Model.fma_neg_left .nearest fs.1 fs.2 fs.1 (.inr (.inl nz))
  · change Fin64 (T * q + T) at f
    change val (T * q + T) ≠ 0 at n0
    change -T * q + -T = -(T * q + T)
    have fs : Fin64 (T * q) ∧ Fin64 T := by
      unfold Fin64 ExecFloat.Binary.isFinite at f ⊢
      rw [ExecFloat.Binary.toModel_hAdd] at f
      exact Model.isFinite_of_isFinite_add fmt_ieee f
    have ft : Fin64 T ∧ Fin64 q := by
      have := fs.1
      unfold Fin64 ExecFloat.Binary.isFinite at this ⊢
      rw [ExecFloat.Binary.toModel_hMul] at this
      exact Model.isFinite_of_isFinite_mul fmt_ieee this
    have nz : val (T * q) + val T ≠ 0 := fun h => n0 (by rw [add_val f, h, r0])
    have m : -T * q = -(T * q) := by
      apply ExecFloat.Binary.toModel_inj.1
      rw [ExecFloat.Binary.toModel_hMul, ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg,
        ExecFloat.Binary.toModel_hMul]
      exact Model.mul_neg_left .nearest ft.1 ft.2
    rw [m]
    apply ExecFloat.Binary.toModel_inj.1
    rw [ExecFloat.Binary.toModel_hAdd, ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg,
      ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_hAdd]
    exact Model.add_neg_neg .nearest fs.1 fs.2 (.inr (.inl nz))

/-- **The signed select value**, for `|y·l| ≥ 1080`. -/
theorem satS_eq (sg : BitVec 64) {y l : Binary64} (fy : Fin64 y) (fl : Fin64 l)
    (h : ¬ (absW (y * l)).toNat < w1080.toNat) : satS sg (y * l) = xorV sg (satV (y * l)) := by
  obtain ⟨b1, b2⟩ := (big fy fl).2 h
  have key : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * l)) >>> 63 =
      if val y * val l < 0 then 1#64 else 0#64 := by
    have z0 : val y * val l ≠ 0 := fun g => by
      rw [g, abs_zero] at b1
      norm_num at b1
    have top : ∀ w : ℕ, w < 2 ^ 64 → BitVec.ofNat 64 w >>> 63 = if 2 ^ 63 ≤ w then 1#64 else 0#64 := by
      intro w hw
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
      split_ifs
      · rw [show (1#64).toNat = 1 from rfl]; omega
      · rw [show (0#64).toNat = 0 from rfl]; omega
    rcases mul_cases fy fl z0 with ⟨ft, vt⟩ | ⟨-, et⟩
    · have nb : 1078 ≤ |val (y * l)| := by
        have e : |Model.roundAt fmt (val y * val l) - val y * val l| ≤
            1 / 9007199254740992 * |val y * val l| + 1 / 2 ^ 200 := weaken_η (roundAt_err _)
        rw [← vt] at e
        have a := abs_sub_abs_le_abs_sub (val y * val l) (val (y * l))
        rw [abs_sub_comm] at a
        linarith only [e, a, b1]
      have hN : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (y * l) % 2 ^ 63 := by
        by_contra c
        have := abs_val_lt_of_word (not_le.1 c)
        have d : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        linarith only [this, d, nb]
      have s := sign_word ft hN
      have sg' : val (y * l) < 0 ↔ val y * val l < 0 := by
        constructor
        · intro g
          by_contra c
          have := roundAt_nonneg (not_lt.1 c)
          rw [← vt] at this
          linarith only [this, g]
        · intro g
          have := Model.roundAt_mono fmt g.le
          rw [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero, ← vt] at this
          refine lt_of_le_of_ne this fun c => ?_
          rw [c, abs_zero] at nb
          norm_num at nb
      rw [top _ (toNatBits_lt64 _)]
      by_cases g : val y * val l < 0
      · have c : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits (y * l) := by
          by_contra c
          exact lt_asymm (s.1 (not_le.1 c)) (sg'.2 g)
        rw [ite_eq_left g, ite_eq_left c]
      · have c : ¬ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits (y * l) := fun c => g (sg'.1 (s.2 c))
        rw [ite_eq_right g, ite_eq_right c]
    · rw [et]
      split_ifs <;> decide
  unfold satS xorV
  rw [key, b2]
  congr 2
  rw [BitVec.xor_comm]
  congr 1
  split_ifs
  · decide
  · decide

/-- What `|X| ≤ 1022` and a narrow enough promise give about the value. -/
theorem close_ne {z : Binary64} {X : ℝ} {p : ℤ} (hp : p ≤ 30) (h : Close64 z ((2 : ℝ) ^ X) p)
    (h1 : -1022 ≤ X) (h2 : X ≤ 1022) : Fin64 z ∧ val z ≠ 0 := by
  have r0 := Mathri.Real.two_rpow_pos X
  have fl := Int.floor_le X
  have fu := Int.lt_floor_add_one X
  have lo : (-1022 : ℤ) ≤ ⌊X⌋ := Int.le_floor.2 (by exact_mod_cast h1)
  have hi : ⌊X⌋ ≤ 1022 := by
    have : (⌊X⌋ : ℝ) ≤ 1022 := fl.trans h2
    exact_mod_cast this
  have below : (2 : ℝ) ^ ⌊X⌋ ≤ (2 : ℝ) ^ X := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) fl
  have above : (2 : ℝ) ^ X < (2 : ℝ) ^ (⌊X⌋ + 1) := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact fu)
  have u := ulp_le_of_lt (E := ⌊X⌋ + 1) r0.ne' (by omega) (by rw [abs_of_pos r0]; exact above)
  have u' : (2 : ℝ) ^ p * ulp ((2 : ℝ) ^ X) ≤ (2 : ℝ) ^ X / 2 ^ 22 := by
    have a := mul_le_mul (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp) u
      (le_trans (by positivity) (ulp_ge _)) (two_zpow_pos _).le
    have e : (2 : ℝ) ^ (30 : ℤ) * 2 ^ (⌊X⌋ + 1 - 53) = 2 ^ ⌊X⌋ / 2 ^ 22 := by
      rw [show ⌊X⌋ + 1 - 53 = ⌊X⌋ + (-52) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, show (2 : ℝ) ^ (30 : ℤ) = 2 ^ 30 by norm_num]
      ring
    rw [e] at a
    exact a.trans (div_le_div_of_nonneg_right below (by positivity))
  rcases h with ⟨f, b⟩ | ⟨-, b⟩
  · refine ⟨f, fun g => ?_⟩
    rw [g, zero_sub, abs_neg, abs_of_pos r0] at b
    have := b.trans u'
    linarith only [this, r0]
  · rw [abs_of_pos r0] at b
    have a : (2 : ℝ) ^ X < (2 : ℝ) ^ (1023 : ℤ) :=
      above.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have m : (2 : ℝ) ^ (1023 : ℤ) * (1 + 1 / 2 ^ 22) ≤ max64 := by
      rw [max64_def]; norm_num
    have := b.trans_le (add_le_add le_rfl u')
    have e : (2 : ℝ) ^ X + (2 : ℝ) ^ X / 2 ^ 22 = 2 ^ X * (1 + 1 / 2 ^ 22) := by ring
    rw [e] at this
    exact absurd (this.trans (mul_lt_mul_of_pos_right a (by positivity))) (not_lt.2 m)

/-! ## The kernel in plain binary64 -/

/-- `±fsT E v`: the sign goes into the word of the table entry. -/
def fsTs (E : List (BitVec 64)) (sg : BitVec 64) (v : Binary64) : Binary64 :=
  let b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  ExecFloat.Binary.ofNatBits
    (((b <<< 44) + E.getD ((((b &&& 255#64) <<< 1).setWidth 32).toNat % E.length) 0) ^^^ sg).toNat

theorem fsTs_eq (E : List (BitVec 64)) (sg : BitVec 64) (v : Binary64) : fsTs E sg v = xorV sg (fsT E v) := by
  unfold fsTs xorV fsT
  simp only
  rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_comm]

/-- `±2^t` by the formula of `expV`. -/
def expVs (nf : Bool) (E : List (BitVec 64)) (S : Poly) (sg : BitVec 64) (t : Binary64) : Binary64 :=
  let v := t + d64 wSH44
  let rr := t - (v - d64 wSH44)
  ma nf (fsTs E sg v) (rr * S.P rr) (fsTs E sg v)

/-- `selRun` with the sign. -/
def selRunS (nf : Bool) (E : List (BitVec 64)) (S : Poly) (sg : BitVec 64) (y r s : Binary64) :
    Binary64 × BitVec 64 × Unit :=
  let t := y * ltL nf S r s
  (if decide ((absW t).toNat < w1080.toNat) then expVs nf E S sg t else satS sg t, absW t, ())

/-- On `[s, r, y, sg, …]`. -/
def selIRs (nf : Bool) (E : List (BitVec 64)) (S : Poly) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .u64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "t = y*(s + log2(1 + r)) = y*log2|x|") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
  (.let_ "l" (maIR nf (v# 0) (S.QIR (v# 2) (v# 0)) (maIR nf (v# 2) (.f64 Fs.wC1h) (v# 1)))
  (.let_ "t" (.mul64 (v# 4) (v# 0))
  (.let_ "at" (.and (.bits64 (v# 0)) (.word mask))
  (.note (.rem "2^t = T*(1 + rr*P(rr)): T from the table, rr the rest of t. This runs for every t: for") <|
   .note (.rem "|t| >= 1080 the select at the end drops the result. T takes the sign of x^n (sg)") <|
  .let_ "v" (.add64 (v# 1) (.f64 wSH44))
  (.let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "b" (.bits64 (v# 1))
  (.let_ "T" (.ofBits64 (.xor (.iadd (.shl (v# 0) 44) (.table "" E (.trunc (.shl (.and (v# 0) (.word 255#64)) 1))))
    (v# 10)))
  (.let_ "e" (maIR nf (v# 0) (.mul64 (v# 2) (S.PIR (v# 2))) (v# 0))
  (.note (.rem "+inf, or +0 for t < 0, with the same sign") <|
   .let_ "sat" (.ofBits64 (.xor (.and (.isub (.shr (.bits64 (v# 6)) 63) (.word 1#64))
    (.word 0x7ff0000000000000#64)) (v# 12)))
  (.tcons (.ite (.ult (v# 6) (.word w1080)) (v# 1) (v# 0)) (.tcons (v# 6) .tnil)))))))))))

theorem selIRs_eval (nf : Bool) (E : List (BitVec 64)) (S : Poly) {Γ : List Ty}
    (y r s : Binary64) (sg : BitVec 64) (ρ : Env Γ) :
    (selIRs nf E S).evalP P0 (.cons s (.cons r (.cons y (.cons sg ρ)))) = selRunS nf E S sg y r s := by
  simp only [selIRs, Exp.evalP, Env.get, S.evQ, S.evP, maIR_eval, decide_eq_true_eq]
  unfold selRunS expVs satS fsTs
  simp only [decide_eq_true_eq]
  rfl

/-- **The signed kernel** gives the unsigned one with the sign, where the latter is finite and not `0`, or is
not used. -/
theorem selRunS_eq (nf : Bool) (E : List (BitVec 64)) (S : Poly) {sg : BitVec 64} (hs : IsSign sg)
    {y r s : Binary64} (fy : Fin64 y) (fl : Fin64 (ltL nf S r s))
    (h : (selRun nf E S y r s).2.1.toNat < w1080.toNat →
      Fin64 (selRun nf E S y r s).1 ∧ val (selRun nf E S y r s).1 ≠ 0) :
    selRunS nf E S sg y r s = (xorV sg (selRun nf E S y r s).1, (selRun nf E S y r s).2.1, ()) := by
  unfold selRunS selRun at *
  simp only at h ⊢
  by_cases a : (absW (y * ltL nf S r s)).toNat < w1080.toNat
  · have d := decide_eq_true a
    rw [ite_eq_left d] at h
    rw [ite_eq_left d, ite_eq_left d]
    obtain ⟨f, n⟩ := h a
    unfold expVs
    unfold expV at f n ⊢
    simp only [fsTs_eq]
    exact Prod.ext (ma_xor nf hs f n) rfl
  · have d : ¬ decide ((absW (y * ltL nf S r s)).toNat < w1080.toNat) = true := fun c => a (of_decide_eq_true c)
    rw [ite_eq_right d, ite_eq_right d]
    exact Prod.ext (satS_eq sg fy fl a) rfl

end Mathri.Pow.F64.Sel

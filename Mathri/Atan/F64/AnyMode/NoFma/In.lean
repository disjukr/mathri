/-
The binary64 `atan_in` of every rounding mode without FMA, on the double-double `Mathri.Atan.anfHL`: the
shell of `Mathri.F64.endsDD` on `2^-27 ≤ |x| < 2^54` with the accurate path of `atan_in`, which is in integer
arithmetic.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Spec
public import Mathri.Atan.F64.IN.Inst
public import Mathri.F64.InShellM
import Mathri.Atan.F64.IN.SpecAtan
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.SpecReal
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The tiny, huge and special inputs. -/
def anfRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3e40000000000000#64))
    (.note (.rem "|x| < 2^-27: atan x is just inside x, toward zero (zeros: both ends are x).")
      (.let_ "x" (v# 2) (.let_ "e" (.bits64 (.neg64 (v# 3))) endsSIR)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ite (.note (.rem "|x| >= 2^54, infinities included: atan x is between +-RN(pi/2) and the next \
          binary64 away from zero.") (.ult (v# 1) (.word 0x8000000000000000#64)))
        (.tcons (.f64 wPI2h) (.tcons (.f64 wPI2hU) .tnil))
        (.tcons (.f64 wNPI2hU) (.tcons (.f64 wNPI2h) .tnil)))
      (.let_ "nan" (.note (.rem "NaN: both ends are NaN.") (.ofBits64 (.word 0x7ff8000000000000#64)))
        (.tcons (v# 0) (.tcons (v# 0) .tnil))))

/-- `2^-27 ≤ |x| < 2^54`, on the words. -/
def anfMidIR : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 0) (.word 0x3e40000000000000#64)) (.word 0x0510000000000000#64)

/-- `atan_in` without FMA. -/
def anfInFn (name : String) : Fn1DI :=
  ⟨name, inShellIR "atan_in: the two neighboring doubles around atan x, the lower one first. The float \
      operations may round in any mode." anfMidIR
    (.call (ps := [.f64]) (params := ["x"]) "atan_hl_any_nf" .hot anfHLIR (.tcons (v# 2) .tnil)) wAmE
    (truncEndsIR (.let_ "ux" (v# 7)
      (F64.CR.Inst.accCall "atan_accurate_in" F64.IN.Inst.atanBody _))) anfRestIR⟩

private theorem anf_acc_noRnd (Γ : List Ty) :
    (F64.CR.Inst.accCall "atan_accurate_in" F64.IN.Inst.atanBody Γ).noRnd = true := by
  have h : (F64.IN.Inst.atanBody).noRnd = true :=
    compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  simp only [F64.CR.Inst.accCall, Exp.noRnd, Bool.and_true]; exact h

private theorem anf_mid_eval (x : Binary64) :
    anfMidIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 := by
  simp only [anfMidIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem anf_rest_eval (x : Binary64) :
    anfRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 then
        ((endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).1,
          (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).2, ())
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 then
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (d64 wPI2h, d64 wPI2hU, ())
        else (d64 wNPI2hU, d64 wNPI2h, ())
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ()) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  simp only [anfRestIR, env3, Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval,
    F64.word64_abs_toNat, hw]
  rfl

/-- **`atan_in` without FMA in the mode `m`** (axiom `Mathri.TMD.atan_in_tmd`). -/
theorem anfIn_spec (name : String) (m : Mode) : AtanSpec64In ((anfInFn name).runM m) := by
  have run : ∀ x, (anfInFn name).runM m x = _ := fun x =>
    inShellIR_cases m rfl (by
        simp only [truncEndsIR, Exp.noRnd, anf_acc_noRnd, Bool.true_and]; rfl) rfl name x
      (h := (anfHL m x).1) (l := (anfHL m x).2) (anfHLIR_evalM m _ x)
      (S := truncEnds (atanAccInF F64.CR.AccData.D (bits64 x)))
      fun d ub lb w => truncEndsIR_eval _ _ rfl
  -- outside the main range
  have out : ∀ x, ¬ (996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52) →
      (anfInFn name).runM m x =
        (((anfRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x))).1,
          ((anfRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x))).2.1) := by
    intro x h
    rw [run, ite_eq_right (mt (anf_mid_eval x).1 h)]
  have low : ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 →
      (anfInFn name).runM m x = endsSF x (bits64 (-x)) := by
    intro x h
    rw [out x (by omega), anf_rest_eval, ite_eq_left h]
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have e54 : (2 : ℝ) ^ ((1077 : ℕ) - 1023 : ℤ) = 2 ^ 54 := by norm_num
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · rw [low x ht]
      have small := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rw [e27] at small
      by_cases h0 : val x = 0
      · rw [show bits64 (-x) = _ from rfl, endsSF_zero_val x (neg_fin hx)
          (by rw [val_neg hx, h0, neg_zero]), h0, Real.arctan_zero, ← h0]
        exact enclX_self hx
      · exact atan_tiny_encl hx h0 small.le
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52
    · have hhi := abs_lt_of_word hx (T := 1077) (by norm_num) (by omega)
      rw [e54] at hhi
      rw [run, ite_eq_left ((anf_mid_eval x).2 (by omega))]
      obtain ⟨-, hE⟩ := F64.IN.Inst.accInAtan x hx hlo hhi
      exact endsDD_enclX m (anf_near m hx hlo) (atan_strict_big hx hlo hE)
    · have hhi := (le_abs_of_word hx (T := 1077) (by norm_num) (by omega)).1
      rw [e54] at hhi
      rw [out x (by omega), anf_rest_eval, ite_eq_right ht, ite_eq_left (by omega)]
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      have hwa : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
      obtain ⟨e1, e2⟩ := sp64_atan_big hwa
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine atan_strict_big hx (by rw [hxa]; exact le_trans (by norm_num) hwa) ?_
      split_ifs with hs
      · rw [sp64_val_sign hx hn, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]
        exact pi2_encl e1 e2
      · rw [sp64_val_sign hx hn, ite_eq_right_of_eq_false _ _ (eq_false hs)]
        refine pi2_encl_neg ?_
        rw [← Real.arctan_neg, neg_one_mul, neg_neg]
        exact pi2_encl e1 e2
  · rw [out _ (by decide +kernel), anf_rest_eval, ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    rfl
  · rw [out _ (by decide +kernel), anf_rest_eval, ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel), ite_eq_right (by decide +kernel)]
    rfl
  · have h := sp64_nan_word hx
    rw [out x (by omega), anf_rest_eval, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    rw [low x (by omega)]
    exact endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero])

end Mathri.Atan

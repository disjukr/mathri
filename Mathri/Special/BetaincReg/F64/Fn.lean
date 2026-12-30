/-
**`betainc_reg`** in binary64 from its core on finite `a, b > 0` and `0 < x < 1` (`fnF`), and its program (`fnE`). Outside that range the words
decide (`coldF`), as in binary32.
-/
module

public import Mathri.Special.BetaincReg.F64.SideIR
public import Mathri.Special.BetaincReg.Spec64
public import Mathri.F64.Word
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)
open Mathri.Special.GammaInc (one64)

/-- NaN or negative. -/
def badW (u : BitVec 64) : Bool := if decide (u = 0x8000000000000000#64) then false else decide ((0x7ff0000000000000#64).toNat < u.toNat)
/-- NaN, negative or above 1. -/
def badX (u : BitVec 64) : Bool := if decide (u = 0x8000000000000000#64) then false else decide ((0x3ff0000000000000#64).toNat < u.toNat)
def zeroW (u : BitVec 64) : Bool := decide (u &&& 0x7fffffffffffffff#64 = 0#64)
def infW (u : BitVec 64) : Bool := decide (u = 0x7ff0000000000000#64)
def oneW (u : BitVec 64) : Bool := decide (u = 0x3ff0000000000000#64)
def nan64 : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff8000000000000

def coldF (ua ub ux : BitVec 64) : Binary64 :=
  if badW ua then nan64 else if badW ub then nan64 else if badX ux then nan64
  else if zeroW ua && zeroW ub then nan64
  else if infW ua && infW ub then nan64
  else if zeroW ux then zero64
  else if oneW ux then one64
  else if zeroW ua then one64
  else if infW ub then one64
  else zero64

/-- `a` and `b` finite and positive, `0 < x < 1`. -/
def goodW (ua ub ux : BitVec 64) : Bool :=
  if (ua - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
    (if (ub - 1#64).toNat < (0x7fefffffffffffff#64).toNat then decide ((ux - 1#64).toNat < (0x3fefffffffffffff#64).toNat) else false)
  else false

def fnF (core : Binary64 → Binary64 → Binary64 → Binary64) (a b x : Binary64) : Binary64 :=
  if goodW (bits64 a) (bits64 b) (bits64 x) then core a b x else coldF (bits64 a) (bits64 b) (bits64 x)

/-! ## The program -/

def badIR {Γ : List Ty} (m : BitVec 64) (u : Var Γ .u64) : Exp Γ .bool :=
  .ite (.eq (.var u) (.word (0x8000000000000000#64))) (.bconst false) (.ult (.word m) (.var u))
def zeroIR {Γ : List Ty} (u : Var Γ .u64) : Exp Γ .bool := .eq (.and (.var u) (.word 0x7fffffffffffffff#64)) (.word 0#64)
def isIR {Γ : List Ty} (m : BitVec 64) (u : Var Γ .u64) : Exp Γ .bool := .eq (.var u) (.word m)
def bothIR {Γ : List Ty} (p q : Exp Γ .bool) : Exp Γ .bool := .ite p q (.bconst false)
def nanIR {Γ : List Ty} : Exp Γ .f64 := .f64 0x7ff8000000000000

/-- `coldF`, on `[ux, ub, ua]`. -/
def coldIR : Exp [.u64, .u64, .u64] .f64 :=
  .note (.rem "Outside a, b > 0 and 0 < x < 1. NaN for NaN, a < 0, b < 0, x < 0 and x > 1, and where a and b are both 0 or") <|
  .note (.rem "both +inf; else 0 at x = 0, 1 at x = 1, and in between 1 for a = 0 and b = +inf, 0 for b = 0 and a = +inf.") <|
  .ite (badIR 0x7ff0000000000000#64 (.succ (.succ .zero))) nanIR <| .ite (badIR 0x7ff0000000000000#64 (.succ .zero)) nanIR <|
  .ite (badIR 0x3ff0000000000000#64 .zero) nanIR <|
  .ite (bothIR (zeroIR (.succ (.succ .zero))) (zeroIR (.succ .zero))) nanIR <|
  .ite (bothIR (isIR 0x7ff0000000000000#64 (.succ (.succ .zero))) (isIR 0x7ff0000000000000#64 (.succ .zero))) nanIR <|
  .ite (zeroIR .zero) (.f64 0) <|
  .ite (isIR 0x3ff0000000000000#64 .zero) (.f64 0x3ff0000000000000) <|
  .ite (zeroIR (.succ (.succ .zero))) (.f64 0x3ff0000000000000) <|
  .ite (isIR 0x7ff0000000000000#64 (.succ .zero)) (.f64 0x3ff0000000000000) (.f64 0)

theorem coldIR_eval (ua ub ux : BitVec 64) : coldIR.evalP rwPool (.cons ux (.cons ub (.cons ua .nil))) = coldF ua ub ux := by
  have k : ∀ (p q : Prop) [Decidable p] [Decidable q], ((if p then decide q else false) = true) = (p ∧ q) := fun p q _ _ => by
    by_cases h : p <;> simp only [h, ite_true, ite_false, true_and, false_and, decide_eq_true_eq, Bool.false_eq_true]
  simp only [coldIR, badIR, zeroIR, isIR, bothIR, nanIR, Exp.evalP, Env.get, coldF, badW, badX, zeroW, infW, oneW, Bool.and_eq_true, decide_eq_true_eq, k]
  rfl

/-- The program: `a` is the first argument, `K` its core. -/
def fnE (b : Bool) (K : Exp [.u64, .u64, .u64, .f64, .f64, .f64] .f64) (name : String) : Fn3D :=
  ⟨name, .let_ "ua" (.bits64 (v# 2)) <| .let_ "ub" (.bits64 (v# 2)) <| .let_ "ux" (.bits64 (v# 2)) <|
    .ite (.ite (.ult (.isub (v# 2) (.word 1#64)) (.word 0x7fefffffffffffff#64))
        (.ite (.ult (.isub (v# 1) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.ult (.isub (v# 0) (.word 1#64)) (.word 0x3fefffffffffffff#64)) (.bconst false))
        (.bconst false))
      K
      (.call (ps := [.u64, .u64, .u64]) (params := ["ua", "ub", "ux"]) (nm b "betainc_cold") .cold coldIR (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))⟩

theorem fnE_run (b : Bool) {K : Exp [.u64, .u64, .u64, .f64, .f64, .f64] .f64} {core : Binary64 → Binary64 → Binary64 → Binary64} (name : String)
    (hK : ∀ ux ub ua x b a, K.evalP rwPool (.cons ux (.cons ub (.cons ua (.cons x (.cons b (.cons a .nil)))))) = core a b x) (a B x : Binary64) :
    (fnE b K name).run a B x = fnF core a B x := by
  have h2 := coldIR_eval (bits64 a) (bits64 B) (bits64 x)
  unfold fnF goodW
  rw [← h2, ← hK (bits64 x) (bits64 B) (bits64 a) x B a]
  change (fnE b K name).body.evalP rwPool (.cons x (.cons B (.cons a .nil))) = _
  unfold fnE
  generalize coldIR = c
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.BetaincReg.F64

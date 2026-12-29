/-
`log1pmx` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without. On the word `w` of `x`
and `a`, that of `|x|`:

    2^-64 ≤ |x| < 1/16              the kernel near 0 (`nearF`)
    1/16 ≤ |x|, -1 < x < 2^64       the kernel on log(1 + x) (`farF`)
    otherwise, out of line:
      x = ±0                        +0
      |x| < 2^-64                   (-x/2)·x
      x ≥ 2^64, +∞                  -x                      log(1 + x) is below half an ulp
      x = -1                        -∞                      divide-by-zero
      x < -1, -∞, NaN               NaN                     invalid
-/
module

public import Mathri.Special.Log1pmx.F64.Near
public import Mathri.Special.Log1pmx.F64.Far
public import Mathri.IR.Cold
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Log1pmx.F64

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The words of `2^-64`, `1/16`, `2^64`. -/
def wT0 : BitVec 64 := 0x3bf0000000000000#64
def wT1 : BitVec 64 := 0x3fb0000000000000#64
def wT2 : BitVec 64 := 0x43f0000000000000#64

/-- The other `x`. -/
def slowF (x : Binary64) : Binary64 :=
  if (absW x).toNat < wT0.toNat then
    if absW x = 0#64 then zero64 else d64 wNH * x * x
  else if (bits64 x).toNat < (0x7ff0000000000001#64).toNat then -x
  else if bits64 x = 0xbff0000000000000#64 then ninf64
  else d64 wNaN64

/-- The model. -/
def lF (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  if (absW x - wT0).toNat < (wT1 - wT0).toNat then nearF b x
  else if (absW x - wT1).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wT2 - wT1 else 0x3ff0000000000000#64 - wT1).toNat
    then farF b W x
  else slowF x

/-- The program on the other `x`. -/
def slowFn : Fn1D := ⟨"log1pmx_slow",
  -- w: [w, x], a: [a, w, x]
  .let_ "w" (.bits64 (v# 0))
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "|x| < 2^-64: -x^2/2, rounded once; +0 at zero.")
  <| .ite (.ult (v# 0) (.word wT0))
    (.ite (.eq (v# 0) (.word 0#64)) (.ofBits64 (.word 0#64)) (.mul64 (.mul64 (.f64 wNH) (v# 2)) (v# 2)))
    (.note (.rem "\nx >= 2^64 and +inf: log(1 + x) is below half an ulp of x.")
    <| .ite (.ult (v# 1) (.word 0x7ff0000000000001#64)) (.neg64 (v# 2))
      (.note (.rem "\nx = -1 gives -inf (pole); x < -1 and NaN give NaN.")
      <| .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))⟩

/-- The program. -/
def lFn (b : Bool) (W : L64Words) (name : String) : Fn1D := ⟨name,
  .let_ "w" (.note (.rem "log(1 + x) - x.") (.bits64 (v# 0)))
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (.isub (v# 0) (.word wT0)) (.word (wT1 - wT0)))
    (nearIR b)
    (.ite (.expect (.ult (.isub (v# 0) (.word wT1))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word (wT2 - wT1))
          (.word (0x3ff0000000000000#64 - wT1)))) true)
      (farIR b W)
      (.note (.rem "\nTiny and huge x, x <= -1, NaN.") (slowFn.cold "log1pmx_slow" (v# 2))))))⟩

theorem slowFn_run (x : Binary64) : slowFn.run x = slowF x := by
  unfold slowFn Fn1D.run Exp.eval slowF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem lFn_run (b : Bool) (W : L64Words) (name : String) (x : Binary64) :
    (lFn b W name).run x = lF b W x := by
  unfold lFn lF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  refine if_congr Iff.rfl (nearIR_eval b _ _ x) (if_congr ?_ (farIR_eval b W _ _ _ x) (slowFn_run x))
  split_ifs <;> exact Iff.rfl

end Mathri.Special.Log1pmx.F64

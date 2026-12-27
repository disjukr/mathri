/-
A fast path of `mathri_expm1_in` without FMA in the caller's rounding mode (`Mathri.TryIn`): the `(s, l, w)`
of the correctly rounding program `emNfCRFn` with the two-ended rounding test (`Mathri.Expm1.endsW`), and
constant or integer ends beyond it; NaN where undecided.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
public import Mathri.Expm1.F64.AnyMode.NoFma.TryEnds
public import Mathri.Expm1.Promise
public import Mathri.Promise.TryIn
public import Mathri.Expm1.F64.Fn

@[expose] public section

namespace Mathri.Expm1.F64.AnyMode.NoFma.Try

open Mathri.IR Mathri.Expm1 Mathri.Exp Mathri.F64 FloatLib.Floats

/-- The word of `710`, from which `e^x - 1 ≥ 2^1024`. -/
def wOvf : BitVec 64 := 0x4086300000000000#64

/-- The end of the polynomial path, on `PolyCtx`. -/
def polyEndsIR {Γ : List Ty} : Exp (PolyCtx Γ) (.tup [.f64, .f64]) :=
  .let_ "sh" (v# 8) (.let_ "tl" (v# 2) (.let_ "wd" (v# 2) (endsWIR (v# 2))))

/-- The end of the exp path, on `ArmCtx`. -/
def armEndsIR {Γ : List Ty} : Exp (ArmCtx Γ) (.tup [.f64, .f64]) :=
  .let_ "sh" (v# 3) (.let_ "tl" (v# 2) (.let_ "wd" (v# 2) (endsWIR (.mul64 (v# 2) (v# 16)))))

/-- The program on `x` (variable 0). -/
def tryIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "e^x - 1 in an interval, or (NaN, NaN) where undecided.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wTinyE))
    (.note (.rem "|x| < 2^-54: x and the next double up, x at zero.") <|
      .let_ "z" (v# 2) (.let_ "e" (v# 1) endsSIR))
    (.ite (.ult (v# 0) (.word wPolyA))
      (.let_ "x" (v# 2) (polyNfIR polyEndsIR))
      (.ite (.ult (.word wFarE) (v# 1))
        (.ite (.ult (v# 0) (.word wNfInf))
          (.note (.rem "x <= -40: e^x < 2^-57, so e^x - 1 is just above -1.") <|
            constPIR 0xbff0000000000000 0xbfefffffffffffff) nanPIR)
        (.ite (.expect (.ult (v# 0) (.word wNf708)) true)
          (.let_ "x" (v# 2) (kerArmNfIR armEndsIR))
          (.ite (.ult (.isub (v# 1) (.word wOvf)) (.word (wNfInf - wOvf)))
            (.note (.rem "Overflow: the largest finite double and +inf.") <|
              constPIR 0x7fefffffffffffff 0x7ff0000000000000) nanPIR))))))

/-- The program of `mathri_expm1_in` in the caller's mode, without FMA. -/
def tryFn : Fn1DI := ⟨"mathri_expm1_in", tryIR⟩

end Mathri.Expm1.F64.AnyMode.NoFma.Try

/-
A fast path of the interval versions of `b^x - 1` without FMA in the caller's rounding mode (`Mathri.TryIn`):
the `(s, l, w)` of the correctly rounding program `bxNfCRFn` with the two-ended rounding test
(`Mathri.Expm1.endsW`), and constant ends beyond it; NaN where undecided. `mathri_exp2m1_in` and
`mathri_exp10m1_in` instantiate it.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Expm1.F64.AnyMode.NoFma.TryIn

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Expm1.F64.AnyMode.NoFma.Try (armEndsIR)

/-- The word of `2^-1021`: below it `b^x - 1` can be subnormal. -/
def wTryLo : BitVec 64 := 0x0020000000000000#64

/-- The end of the polynomial path, on `BxCtx`. -/
def bxPolyEndsIR {Γ : List Ty} : Exp (BxCtx Γ) (.tup [.f64, .f64]) :=
  .let_ "sh" (v# 11) (.let_ "tl" (v# 2) (.let_ "wd" (v# 2) (endsWIR (v# 2))))

/-- The path below `2^-56` on `x` (variable 0). -/
def bxTinyEndsIR (B : BaseW) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "x*log(b) in double-double, scaled by 2^540; the error is below |x| times the result.") <|
    .let_ "X" (.mul64 (v# 0) (.f64 wUp540))
    (bxDDIR B
      (.let_ "k" (.add64 (.mul64 (.ofBits64 (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)))
          (.f64 wEight)) (.f64 wP97))
      (.let_ "s" (v# 2)
      (.let_ "l" (v# 2)
      (.let_ "wd" (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))) (v# 2))
        (endsWIR (.mul64 (v# 2) (.f64 wDn540))))))))

/-- The program on `x` (variable 0), `wOv` the word from which `b^x - 1 ≥ 2^1024`. -/
def bxTryIR (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (wOv : BitVec 64) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "b^x - 1 in an interval, or (NaN, NaN) where undecided.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word B.aPoly))
    (.ite (.ult (v# 0) (.word wTinyB))
      (.ite (.ult (v# 0) (.word wTryLo)) nanPIR (.let_ "x" (v# 2) (bxTinyEndsIR B.toBaseW)))
      (.let_ "x" (v# 2) (bxArmNfIR B.toBaseW bxPolyEndsIR)))
    (.ite (.ult (.word B.farU) (v# 1))
      (.ite (.ult (v# 0) (.word wNfInf))
        (.note (.rem "x <= -F: b^x < 2^-57, so b^x - 1 is just above -1.") <|
          constPIR 0xbff0000000000000 0xbfefffffffffffff) nanPIR)
      (.ite (.expect (.ult (v# 0) (.word B.wSq)) true)
        (.let_ "x" (v# 2) (bxKerNfIR kerIR armEndsIR))
        (.ite (.ult (.isub (v# 1) (.word wOv)) (.word (wNfInf - wOv)))
          (.note (.rem "Overflow: the largest finite double and +inf.") <|
            constPIR 0x7fefffffffffffff 0x7ff0000000000000) nanPIR)))))

end Mathri.Expm1

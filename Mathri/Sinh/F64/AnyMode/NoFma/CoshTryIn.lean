/-
A fast path of `mathri_cosh_in` without FMA in the caller's rounding mode (`Mathri.TryIn`): as that of `sinh`
(`Mathri.Sinh.shaTryFn`), on the double-double of `chNfCRFn`.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TryIn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 endsSIR)
open Mathri.Expm1 (powW armK wNfStep wNfInf endsWIR nanPIR constPIR)
open Mathri.Exp (acKerNf acKerNfIR)

/-- The end of `cosh`'s middle path, after the kernels at `a` (variables 4 to 6) and `-a`
(variables 0 to 2), `a`, its word and `x`. -/
def chTryMidIR : Exp [.u64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .u64, .f64]
    (.tup [.f64, .f64]) :=
  .note (.rem "D = 2^(ie2 - ie), by the exponent field; N = th2 D is exact") <|
  .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  (.let_ "h" (.add64 (v# 8) (v# 0))
  (.let_ "e" (.sub64 (v# 1) (.sub64 (v# 0) (v# 9)))
  (.let_ "l" (.add64 (.add64 (.mul64 (v# 5) (v# 3)) (v# 9)) (v# 0))
  (.let_ "hh" (v# 2) (.let_ "ll" (v# 1) (.let_ "E" (.f64 wNfE60)
  (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 12) 12) 52)))
    nfZEndsIR))))))))

/-- The program of `cosh` on `x` (variable 0). -/
def chTryIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "cosh x in an interval, or (NaN, NaN) where undecided. a = |x|.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word wAbsMask))
  (.ite (.ult (v# 0) (.word wTryTiny))
    (.note (.rem "|x| < 2^-26: 1 and the next double up, 1 at zero.") <|
      .let_ "z" (.f64 wNfOne) (.let_ "e" (v# 1) endsSIR))
  (.ite (.ult (v# 0) (.word wTryMax))
  (.let_ "a" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word wNfZCosh))
    (.note (.rem "a < 2^-10: cosh a ~ 1 + s (1/2 + s/24), s = a^2") <|
    .let_ "s" (.mul64 (v# 0) (v# 0))
    (.let_ "p" (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wC24)) (.f64 wHalfC)))
    (.let_ "h" (.f64 wOneC) (.let_ "l" (v# 1) (.let_ "E" (.f64 wNfE60)
    (.let_ "two" (.f64 wNfTwo) nfZEndsIR))))))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  (.ite (.lt64 (.f64 wT22) (v# 3))
    (.note (.rem "a > 22: e^-a does not count") <|
      .let_ "h" (v# 2) (.let_ "l" (v# 2) (.let_ "E" (.f64 wNfE60)
      (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 3) 12) 52)))
        nfZEndsIR))))
  (.let_ "na" (.neg64 (v# 3))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  chTryMidIR))))))
  (.ite (.ult (.isub (v# 0) (.word wTryOvf)) (.word (wNfInf - wTryOvf)))
    (.note (.rem "Overflow: the largest finite double and +inf.") <|
      constPIR 0x7fefffffffffffff 0x7ff0000000000000)
    nanPIR)))

/-- The program of `mathri_cosh_in` in the caller's mode, without FMA. -/
def chTryFn : Fn1DI := ⟨"mathri_cosh_in", chTryIR⟩

end Mathri.Sinh

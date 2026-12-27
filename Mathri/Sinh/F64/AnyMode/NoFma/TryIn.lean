/-
A fast path of `mathri_sinh_in` without FMA in the caller's rounding mode (`Mathri.TryIn`): the double-double
of the correctly rounding program `shaNfCRFn` with the two-ended rounding test (`Mathri.Expm1.endsW`), integer
ends for tiny `x` and constant ends for the overflow; NaN where undecided.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.CrFn
public import Mathri.Expm1.F64.AnyMode.NoFma.TryEnds
public import Mathri.Sinh.Promise
public import Mathri.Promise.TryIn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 endsSIR)
open Mathri.Expm1 (powW armK wNfStep wNfInf endsWIR nanPIR constPIR)
open Mathri.Exp (acKerNf acKerNfIR)

/-- The word of `2^-26`, below which the ends are those next to `x` or `1`. -/
def wTryTiny : BitVec 64 := 0x3e50000000000000#64
/-- The word of `690`, up to which the paths run. -/
def wTryMax : BitVec 64 := 0x4085900000000000#64
/-- The word of `711`, from which `sinh` and `cosh` are above `2^1024`. -/
def wTryOvf : BitVec 64 := 0x4086380000000000#64

/-- The end of every path, on `[two, E, l, h, …]`: `h + l` renormalised, the two ends with the width
`|s| E`, multiplied by `two/2`. -/
def nfZEndsIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Renormalise h + l (Fast2Sum), test it at both ends, scale back.") <|
  .let_ "s" (.add64 (v# 3) (v# 2))
  (.let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
  (.let_ "w" (.ofBits64 (.and (.bits64 (.mul64 (v# 1) (v# 3))) (.word wAbsMask)))
    (endsWIR (.mul64 (.mul64 (v# 2) (v# 6)) (.f64 wHalfC)))))

/-- `nfZEndsIR` with the sign of `x`, on `[l, h, …]` (`nfSgnEndIR`). -/
def nfSgnEndsIR {Γ : List Ty} (pos : Exp (.f64 :: .f64 :: Γ) .bool)
    (E : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (two : Exp (.f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "the sign of x") <|
  .let_ "pos" pos
  (.let_ "hs" (.ite (v# 0) (v# 2) (.neg64 (v# 2)))
  (.let_ "ls" (.ite (v# 1) (v# 2) (.neg64 (v# 2)))
  (.let_ "E" E (.let_ "two" two nfZEndsIR))))

/-- `(h, l, E, two)` of `sinh`'s middle path, after the kernels at `a` (variables 4 to 6) and `-a`
(variables 0 to 2), `a`, its word, the word of `x` and `x`. -/
def shaTryMidIR : Exp [.u64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .u64, .u64, .f64]
    (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "D = 2^(ie2 - ie), by the exponent field; N = th2 D is exact") <|
  .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  (.let_ "h" (.sub64 (v# 8) (v# 0))
  (.let_ "e" (.sub64 (.sub64 (v# 9) (v# 0)) (v# 1))
  (.let_ "l" (.add64 (.add64 (.mul64 (.neg64 (v# 5)) (v# 3)) (v# 9)) (v# 0))
  (.tcons (v# 2) (.tcons (v# 0)
    (.tcons (.ite (.ult (v# 13) (.word wNfZ34)) (.f64 wNfE52)
      (.ite (.ult (v# 13) (.word wNfZOne)) (.f64 wNfE38) (.f64 wNfE60)))
    (.tcons (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 9) 12) 52)))
      .tnil))))))))

/-- The program of `sinh` on `x` (variable 0). -/
def shaTryIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "sinh x in an interval, or (NaN, NaN) where undecided. a = |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word wAbsMask))
  (.ite (.ult (v# 0) (.word wTryTiny))
    (.note (.rem "|x| < 2^-26: x and the next double away from zero, x at zero.") <|
      .let_ "z" (v# 2) (.let_ "e" (v# 2) endsSIR))
  (.ite (.ult (v# 0) (.word wTryMax))
  (.let_ "a" (.ofBits64 (v# 0))
  (.unpack (names := ["h", "l", "E", "two"])
    (.ite (.ult (v# 1) (.word wNfZHalf))
    (.note (.rem "a < 1/2: the double-double of the Taylor polynomial") <|
    .unpack (names := ["h", "l"]) shaPolyIR
      (.tcons (v# 1) (.tcons (v# 0)
        (.tcons (.ite (.ult (v# 3) (.word wNfZ38)) (.f64 wNfE60) (.f64 wNfE59))
        (.tcons (.f64 wNfTwo) .tnil)))))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  (.ite (.lt64 (.f64 wT22) (v# 3))
    (.note (.rem "a > 22: e^-a does not count") <|
      .tcons (v# 2) (.tcons (v# 1) (.tcons (.f64 wNfE60)
        (.tcons (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 0) 12) 52)))
          .tnil))))
  (.let_ "na" (.neg64 (v# 3))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  shaTryMidIR)))))
  -- [two, E, l, h, a, ax, ux, x]
  (.let_ "hh" (v# 3) (.let_ "ll" (v# 3)
  (nfSgnEndsIR (.ult (v# 8) (.word wSignB)) (v# 6) (v# 6))))))
  (.ite (.ult (.isub (v# 0) (.word wTryOvf)) (.word (wNfInf - wTryOvf)))
    (.note (.rem "Overflow: the largest finite double and infinity, with the sign of x.") <|
      .ite (.ult (v# 1) (.word wSignB)) (constPIR 0x7fefffffffffffff 0x7ff0000000000000)
        (constPIR 0xfff0000000000000 0xffefffffffffffff))
    nanPIR))))

/-- The program of `mathri_sinh_in` in the caller's mode, without FMA. -/
def shaTryFn : Fn1DI := ⟨"mathri_sinh_in", shaTryIR⟩

end Mathri.Sinh

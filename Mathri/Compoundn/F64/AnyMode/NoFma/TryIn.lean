/-
A fast path of `mathri_compoundn_in` without FMA in the caller's rounding mode (`Mathri.TryInF`): the kernel
of `_cr` (`Mathri.Compoundn.F64.AnyMode.NoFma.nfIR`), ended by the two-ended rounding test
(`Mathri.Pow.F64.AnyMode.inEndIR`); constant ends outside its guard; `n = 0` and `n = 1`, the latter the ends
of the sum `1 + x`; NaN where undecided.
-/
module

public import Mathri.Compoundn.F64.AnyMode.NoFma.Wide
public import Mathri.Pow.F64.AnyMode.NoFma.TryEnds
public import Mathri.F64.EndsSIR

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open Mathri.Pow.F64.AnyMode.NoFma (nanIR finT outT sureIR wMag wSgn)
open Mathri.Expm1 (nanPIR)
open Mathri.Pow.F64.Fs (w1)

/-- The kernel's ends, or those of a sure result, on `[l, h, tl, th, n, x]`. -/
def inTailIR : Exp [.f64, .f64, .f64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["lo", "hi"]) inEndIR
    (.note (.rem "|th| >= 1100: (1 + x)^n is past every binary64, or below every subnormal. An |n| > 2^53,
      which y =") <|
      .note (.rem "(double)n does not hold exactly, is decided only so.") <|
      .ite (.expect (sureIR (v# 5)) false) (bigPIR (.word 0#64) (.ult (.bits64 (v# 5)) (.word wSgn)))
        (.ite (.expect (.ult (.word w54) (.iadd (v# 6) (.word w53))) false) nanPIR
          (.tcons (v# 1) (.tcons (v# 0) .tnil))))

/-- The kernel of `compoundn` on `[n, x]`, under `cnGd`. -/
def inKernIR : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "h", "l"])
    (cnRedIR false T0 E256 finT outT) inTailIR

/-- Whether `(1 + x)^n > 1`, `x ≠ 0` and `n ≠ 0`: `x` and `n` of the same sign. -/
def upIR : Exp [.u64, .f64] .bool :=
  .eq (.ite (.ult (.bits64 (v# 1)) (.word wSgn)) (.word 1#64) (.word 0#64))
    (.ite (.ult (v# 0) (.word wSgn)) (.word 1#64) (.word 0#64))

/-- Outside the kernel's guard: next to `1`, past the range, or NaN. -/
def inOutIR : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "n*x tiny: (1 + x)^n is next to 1. A huge x: it overflows or underflows.") <|
  .ite tinyC (.tcons (.ite upIR (.f64 0x3ff0000000000000) (.f64 0x3fefffffffffffff))
      (.tcons (.ite upIR (.f64 0x3ff0000000000001) (.f64 0x3ff0000000000000)) .tnil))
    (.ite hugeC (bigPIR (.word 0#64) (.ult (v# 0) (.word wSgn))) nanPIR)

/-- The ends of `1 + x`, on `[x]`: `s = 1 + x` rounded, and the sign of `(1 + x) - s` from Fast2Sum. -/
def succIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "The ends of 1 + x: s rounded in the mode, and d = small - (s - big), of the sign of") <|
  .note (.rem "what s lacks.") <|
  .let_ "lt" (.ult (.and (.bits64 (v# 0)) (.word wMag)) (.word 0x3ff0000000000000#64))
  (.let_ "big" (.ite (v# 0) (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "small" (.ite (v# 1) (v# 2) (.f64 0x3ff0000000000000))
  (.let_ "s" (.add64 (.f64 0x3ff0000000000000) (v# 3))
  (.let_ "d" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.let_ "c" (v# 1) (.let_ "e" (.bits64 (v# 1)) endsSIR))))))

/-- `x` is finite, `x ≥ -1 + 2^-53` and `2^-50 ≤ |x| ≤ 2^898`, on `x`: the guard of `cnX`. -/
def cnxE {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .eq (.or
    (.ite (.ult (.isub (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word 0x3cd0000000000000#64))
      (.word 0x3b40000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 x) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64))) (.word 0#64)

/-- The ends of the program `e`, or `[1, 1]` for `n = 0` and the ends of `1 + x` for `n = 1`. -/
def inSelIR (e : Exp [.u64, .f64] (.tup [.f64, .f64])) : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["lo", "hi"]) e
  (.note (.rem "n = 0 gives [1, 1] and n = 1 the ends of 1 + x.") <|
    .let_ "cnx" (cnxE (v# 3))
    (.ite (.expect (.ult (.word 1#64) (v# 3)) true) (.tcons (v# 2) (.tcons (v# 1) .tnil))
      (.ite (v# 0) (.ite (.eq (v# 3) (.word 0#64))
          (.tcons (.f64 0x3ff0000000000000) (.tcons (.f64 0x3ff0000000000000) .tnil))
          (.let_ "x" (v# 4) succIR))
        (.tcons (v# 2) (.tcons (v# 1) .tnil)))))

/-- `(1 + x)^n` in an interval, or `(NaN, NaN)` where undecided. -/
def inIR : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(1 + x)^n in an interval, or (NaN, NaN) where undecided, in the caller's rounding mode.") <|
  inSelIR (.ite cnGd inKernIR inOutIR)

def inFn : Fn2NDI := ⟨"mathri_compoundn_in", inIR⟩

end Mathri.Compoundn.F64.AnyMode.NoFma

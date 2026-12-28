/-
Fast paths of `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` without FMA in the caller's rounding mode
(`Mathri.TryInF`): the kernels of `_cr` (`Mathri.Pow.F64.AnyMode.NoFma.wideIR`, `…pown`'s), ended by the
two-ended rounding test (`Mathri.Pow.F64.AnyMode.inEndIR`); constant ends for a sure overflow or underflow
and for a tiny `y`; NaN where undecided.
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.Pown
public import Mathri.Pow.F64.AnyMode.NoFma.TryEnds
public import Mathri.Pow.F64.TinyY
public import Mathri.IR.IntervalN

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open Mathri.Pow.F64.Fs (tinyG powG' tinyIn)
open Mathri.Expm1 (nanPIR)

/-! ## `pow` and `powr` -/

/-- The kernel's ends, or those of a sure result, on `[l, h, tl, th, …]`. -/
def powInTailIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["lo", "hi"]) inEndIR
    (.note (.rem "|th| >= 1100: x^y is past every binary64, or below every subnormal.") <|
      .ite (.expect (sureIR (v# 5)) false) (bigPIR (.word 0#64) (.ult (.bits64 (v# 5)) (.word wSgn)))
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- The kernel of `pow` on `[y, x]`, under its guard. -/
def powInKernIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "x" (v# 1)
  (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "h", "l"])
    (redKIRt false Tl Ex (v# 1) finT outT) powInTailIR)

/-- `x^y` overflows or underflows past every subnormal: `|x| > 1` with `y > 0`, or `|x| < 1` with `y < 0`. -/
def upHugeIR : Exp [.f64, .f64] .bool :=
  .eq (.ite (.ult (.word wOneW) (.and (.bits64 (v# 1)) (.word wMag))) (.word 1#64) (.word 0#64))
    (.ite (.ult (.bits64 (v# 0)) (.word wSgn)) (.word 1#64) (.word 0#64))

/-- Outside the kernel's guard: a tiny `y`, a huge one, or NaN. -/
def powInOutIR (any : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite tinyG tinyIn (.ite (hugeG any) (bigPIR (.word 0#64) upHugeIR) nanPIR)

/-- `x^y` in an interval, or `(NaN, NaN)` where undecided. -/
def powInIR (any : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x^y in an interval, or (NaN, NaN) where undecided, in the caller's rounding mode.") <|
  .ite powG' powInKernIR (powInOutIR any)

def powInFn : Fn2DI := ⟨"mathri_pow_in", powInIR true⟩
def powrInFn : Fn2DI := ⟨"mathri_powr_in", powInIR false⟩

/-! ## `pown` -/

/-- The sign of `x^n` on `h + l`, the ends, or those of a sure result, on `[l, h, tl, th, ax, n, x]`. -/
def pownInTailIR : Exp [.f64, .f64, .f64, .f64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The sign of x^n, on h + l: negative for x < 0 and an odd n.") <|
  .let_ "sw" (.and (.bits64 (v# 6)) (.shl (v# 5) 63))
  (.let_ "tn" (v# 3)
  (.let_ "hn" (flipIR (.bits64 (v# 3)) (v# 1))
  (.let_ "ln" (flipIR (.bits64 (v# 3)) (v# 2))
  (.unpack (ts := [.f64, .f64]) (names := ["lo", "hi"]) inEndIR
    (.note (.rem "|th| >= 1100: x^n is past every binary64, or below every subnormal. An |n| > 2^53, which y =") <|
      .note (.rem "(double)n does not hold exactly, is decided only so.") <|
      .ite (.expect (sureIR (v# 9)) false) (bigPIR (v# 5) (.ult (.bits64 (v# 9)) (.word wSgn)))
        (.ite (.expect (.ult (.word w54) (.iadd (v# 11) (.word w53))) false) nanPIR
          (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))

/-- The kernel of `pown` on `[n, x]`, under its guard. -/
def pownInKernIR : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "x" axIR
  (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "h", "l"])
    (redKIRt false Tl Ex (.cvt64 (v# 1)) finT outT) pownInTailIR)

/-- `|x|` is normal, on `x` (variable `i`). -/
def normE {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.and (.bits64 x) (.word wMag)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)

/-- The ends of the kernel `e`, or `[1, 1]` for `n = 0` and `[x, x]` for `n = 1`, both exact. -/
def pownSelIR (e : Exp [.u64, .f64] (.tup [.f64, .f64])) : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["lo", "hi"]) e
  (.note (.rem "n = 0 gives [1, 1] and n = 1 gives [x, x], both exact.") <|
    .let_ "nrm" (normE (v# 3))
    (.tcons (.ite (v# 0) (.ite (.eq (v# 3) (.word 0#64)) (.f64 0x3ff0000000000000)
        (.ite (.eq (v# 3) (.word 1#64)) (v# 4) (v# 2))) (v# 2))
      (.tcons (.ite (v# 0) (.ite (.eq (v# 3) (.word 0#64)) (.f64 0x3ff0000000000000)
        (.ite (.eq (v# 3) (.word 1#64)) (v# 4) (v# 1))) (v# 1)) .tnil)))

/-- `x^n` in an interval, or `(NaN, NaN)` where undecided. -/
def pownInIR : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x^n in an interval, or (NaN, NaN) where undecided, in the caller's rounding mode.") <|
  pownSelIR (.ite pownGd pownInKernIR nanPIR)

def pownInFn : Fn2NDI := ⟨"mathri_pown_in", pownInIR⟩

end Mathri.Pow.F64.AnyMode.NoFma

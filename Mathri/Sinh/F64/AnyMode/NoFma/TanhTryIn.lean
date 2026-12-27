/-
A fast path of `mathri_tanh_in` without FMA in the caller's rounding mode (`Mathri.TryIn`): the quotient of the
correctly rounding program `thNfFn true` with the two-ended rounding test (`Mathri.Expm1.endsW`), integer ends
for tiny `x` and constant ends from `20`; NaN where undecided.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TanhFn
public import Mathri.Sinh.F64.AnyMode.NoFma.TryIn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64
open Mathri.Expm1 (wNfInf endsWIR nanPIR constPIR polyNfIR kerArmNfIR)

/-- `thNfEndIR true` with two ends. -/
def thEndsIR {Γ : List Ty} (s l ch cl : Exp Γ .f64) (W2 ch2 : Exp (.f64 :: .f64 :: Γ) .f64)
    (sg3 : Exp (.f64 :: .f64 :: .f64 :: Γ) .u64)
    (sg4 : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .u64) : Exp Γ (.tup [.f64, .f64]) :=
  -- [t, q, …]
  qtNfCall s l ch cl <|
    .note (.rem "tanh a ~ q + t; the width of the test is above its error.") <|
    -- [wq, t, q, …]
      .let_ "wq" (.add64 (.mul64 (.div64 (.add64 (.mul64 (v# 1) W2) W2) ch2) (.f64 wThW))
        (.mul64 (v# 1) (.f64 wThF)))
    -- [sq, wq, t, q, …]
    (.note (.rem "Give q and t the sign of x.") <|
      .let_ "sq" (.ofBits64 (.xor (.bits64 (v# 2)) sg3))
    -- [st, sq, wq, t, q, …]
    (.let_ "st" (.ofBits64 (.xor (.bits64 (v# 2)) sg4))
    -- [w, st, sq, …]
    (.let_ "w" (v# 2)
    (endsWIR (v# 2)))))

/-- The program on `x` (variable 0). -/
def thTryIR : Exp [.f64] (.tup [.f64, .f64]) :=
  -- ux: [ux, x]
  .note (.rem "tanh x = E/(E + 2), E = e^(2a) - 1 and a = |x|, in an interval, or (NaN, NaN) where \
      undecided.") <|
    .let_ "ux" (.bits64 (v# 0))
  -- ax: [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word wThAbs))
  (.ite (.ult (v# 0) (.word wTryTiny))
    (.note (.rem "|x| < 2^-26: x and the next double toward zero, x at zero.") <|
      .let_ "z" (v# 2) (.let_ "e" (.xor (v# 2) (.word wThSign)) endsSIR))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- sg: [sg, a, ax, ux, x]
  (.let_ "sg" (.and (v# 2) (.word wThSign))
  (.ite (.ult (v# 2) (.word wTh20))
  -- y: [y, sg, a, ax, ux, x]
  (.let_ "y" (.add64 (v# 1) (v# 1))
  (.ite (.ult (v# 3) (.word wTh32))
    (.note (.rem "a < 1/32: E by the polynomial of expm1.") <| polyNfIR (
      -- [ch, w, l, …]
      .let_ "ch" (.add64 (.f64 wTh2) (v# 8))
      (.let_ "cl" (.add64 (.sub64 (v# 9) (.sub64 (v# 0) (.f64 wTh2))) (v# 2))
        (thEndsIR (v# 10) (v# 3) (v# 1) (v# 0) (v# 4) (v# 3) (v# 18) (v# 19)))))
    (.note (.rem "Else E = 2^ie*(th + fl) - 1 by the kernel of exp, and E + 2 likewise.") <|
      kerArmNfIR (
      -- [ch, w, l, e, s, aa, b, a, neg, nm, mm, two, K, sb, fl, th, …]
      .let_ "ch" (.add64 (v# 14) (v# 9))
      (.let_ "cl" (.add64 (.sub64 (v# 10) (.sub64 (v# 0) (v# 15))) (v# 14))
        (thEndsIR (v# 5) (v# 3) (v# 1) (v# 0) (v# 4) (v# 3) (v# 21) (v# 22)))))))
  (.ite (.ult (v# 2) (.word wNfInf))
    (.note (.rem "a >= 20: 1 - tanh a < 2^-55, with the sign of x.") <|
      .ite (.ult (v# 3) (.word wSignB)) (constPIR 0x3fefffffffffffff 0x3ff0000000000000)
        (constPIR 0xbff0000000000000 0xbfefffffffffffff))
    nanPIR))))))

/-- The program of `mathri_tanh_in` in the caller's mode, without FMA. -/
def thTryFn : Fn1DI := ⟨"mathri_tanh_in", thTryIR⟩

end Mathri.Sinh

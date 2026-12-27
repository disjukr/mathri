/-
`casin_pe4` and `cacos_pe4` for the directed modes, in the caller's mode. With `X = |x|`, `Y = |y|`,
one kernel gives `N`, the other argument of the `atan2` of the real part, and `Im = arsinh S`:

  `h₁ = √((1-X)² + Y²)`, `h₂ = √((1+X)² + Y²)`, `a = |1-X| + h₁`, `c = 1 + X + h₂`,
  `M = (√(ac) + Y²/√(ac))/2`, `T = Y (√(a/c) + √(c/a))/2`, `(N, S) = (M, T)` up to `X = 1`, else
  `(T, M)`

(`Mathri.Complex.Asin.Bounds`), and from `2^500` up `N = Y`, `Im = log|z| + log 2`. The programs are
partial: they return NaN where a part of the argument is zero or not finite, `|y|` is below
`2^-990`, `|x| = 1`, or the `atan2` does not decide; round-to-nearest's program takes over there
(`Mathri.Complex.orElse`). The proof is `Mathri.Complex.Asin.F64.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Sqrt.Sign
public import Mathri.Complex.Sqrt.Parts
public import Mathri.Atan2.F64.AnyMode.NoFma.Fn
public import Mathri.Asinh.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.AnyMode.NoFma.Fn
public import Mathri.Asinh.F64.AnyMode.NoFma.Err
public import Mathri.Log.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Complex.Asin.F64.AnyMode

open Mathri.IR FloatLib.Floats

/-- The `asinh` of the kernel: faithful in every directed mode. -/
def asinhFn : Fn1D := Mathri.Asinh.NF.asnNfPNFn Mathri.Asinh.NF.KP "mathri_casin_asinh"

/-- The `log` of the far kernel, likewise. -/
def logFn : Fn1D :=
  Mathri.Log.lnaPNFn true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N
    "mathri_casin_log"

/-- The kernel near, on `X = v# 1`, `Y = v# 0`: `(N, arsinh S)`. -/
def nearE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "h1 = |1 - X + iY|, h2 = |1 + X + iY|") <|
  .let_ "p" (abs64E (.sub64 (.f64 0x3ff0000000000000) (v# 1)))
  (.let_ "q" (.add64 (.f64 0x3ff0000000000000) (v# 2))
  (.let_ "yy" (.mul64 (v# 2) (v# 2))
  (.let_ "h1" (.sqrt64 (.add64 (.mul64 (v# 2) (v# 2)) (v# 0)))
  (.let_ "h2" (.sqrt64 (.add64 (.mul64 (v# 2) (v# 2)) (v# 1)))
  (.let_ "a" (.add64 (v# 4) (v# 1))
  (.let_ "c" (.add64 (v# 4) (v# 1))
  (.note (.rem "P = sqrt(a c); T = Y (sqrt(a/c) + sqrt(c/a)) / 2, M = (P + Y (Y/P)) / 2") <|
  .let_ "pr" (.sqrt64 (.mul64 (v# 1) (v# 0)))
  (.let_ "t" (.mul64 (v# 8)
      (.mul64 (.add64 (.sqrt64 (.div64 (v# 2) (v# 1))) (.sqrt64 (.div64 (v# 1) (v# 2))))
        (.f64 0x3fe0000000000000)))
  (.let_ "m" (.mul64 (.add64 (v# 1) (.mul64 (v# 9) (.div64 (v# 9) (v# 1))))
      (.f64 0x3fe0000000000000))
  (.note (.rem "beyond X = 1 the two exchange") <|
  .let_ "far1" (.lt64 (.f64 0x3ff0000000000000) (v# 11))
  (.let_ "n" (.ite (v# 0) (v# 2) (v# 1))
  (.let_ "s" (.ite (v# 1) (v# 2) (v# 3))
  (pairE (v# 1) (call1 asinhFn (v# 0)))))))))))))))

/-- The kernel far, likewise: `N = Y`, `Im = log(|z|^2 2^-1200)/2 + 601 log 2`. -/
def farE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "from 2^500 up: N = Y, and arsinh S = log 2 + log |z|, scaled by 2^-600") <|
  .let_ "u" (.mul64 (v# 1) (.f64 0x1a70000000000000))
  (.let_ "w" (.mul64 (v# 1) (.f64 0x1a70000000000000))
  (.let_ "r" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))
  (pairE (v# 3) (.add64 (.mul64 (call1 logFn (v# 0)) (.f64 0x3fe0000000000000))
    (.f64 0x407a094da44cb901)))))

/-- The kernel: far where `max X Y` is `2^500` or more. -/
def redE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.lt64 (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1)) (.f64 0x5f30000000000000)) nearE farE

/-- `X` is finite and not 1, and `Y` is finite and `2^-990` or more; both nonnegative. -/
def okE {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.ult (.bits64 X) (.word 0x7ff0000000000000#64))
    (.ite (.eq (.bits64 X) (.word 0x3ff0000000000000#64)) (.bconst false)
      (.ult (.isub (.bits64 Y) (.word 0x0210000000000000#64)) (.word 0x7de0000000000000#64)))
    (.bconst false)

/-- NaN in both parts: the program does not decide. -/
def nansE {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) :=
  pairE (.f64 0x7ff8000000000000) (.f64 0x7ff8000000000000)

/-- A program from the kernel on `X` and `Y`: `out` gets `[arsinh S, N, Y, X, y, x]`. -/
def withRedE (X : Exp [.f64, .f64] .f64) (Y : Exp [.f64, .f64, .f64] .f64)
    (out : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In the caller's rounding mode; NaN is undecided.") <|
  .let_ "ax" X
  (.let_ "ay" Y
  (.ite (.expect (okE (v# 1) (v# 0)) true)
    (.unpack (names := ["n", "im"]) (.call (ps := [.f64, .f64]) (params := ["ax", "ay"])
        "mathri_casin_red" .dontCare redE (.tcons (v# 1) (.tcons (v# 0) .tnil))) out)
    nansE))

/-! ## The functions -/

/-- `atan2`, faithful or NaN in every directed mode. -/
def atan2E {Γ : List Ty} (y x : Exp Γ .f64) : Exp Γ .f64 :=
  call2 Mathri.Atan2.F64.AnyMode.nfFn y x

def sinE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  withRedE (abs64E (v# 1)) (abs64E (v# 1))
    (pairE (sgE64 (v# 5) (atan2E (v# 3) (v# 1))) (sgE64 (v# 4) (v# 0)))

def cosE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  withRedE (abs64E (v# 1)) (abs64E (v# 1))
    (pairE (atan2E (v# 1) (v# 5)) (sgE64 (v# 4) (.neg64 (v# 0))))

/-- `casinh z` has the parts of `casin (|y| + i|x|)` exchanged. -/
def sinhE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  withRedE (abs64E (v# 0)) (abs64E (v# 2))
    (pairE (sgE64 (v# 5) (v# 0)) (sgE64 (v# 4) (atan2E (v# 3) (v# 1))))

/-- `cacosh z` has the parts of `cacos z` exchanged. -/
def coshE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  withRedE (abs64E (v# 1)) (abs64E (v# 1))
    (pairE (v# 0) (sgE64 (v# 4) (atan2E (v# 1) (v# 5))))

def sinAlt : Fn2DI := ⟨"mathri_casin_pe4_any", sinE⟩
def cosAlt : Fn2DI := ⟨"mathri_cacos_pe4_any", cosE⟩
def sinhAlt : Fn2DI := ⟨"mathri_casinh_pe4_any", sinhE⟩
def coshAlt : Fn2DI := ⟨"mathri_cacosh_pe4_any", coshE⟩

end Mathri.Complex.Asin.F64.AnyMode

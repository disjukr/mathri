/-
`catanh_pe4` and `catan_pe4` for the directed modes, in the caller's mode. With `X = |x|` and
`Y = |y|` (`catan`: `X = |y|`, `Y = |x|`, the parts exchanged), the parts of `atanh (X + iY)` are

  `log1p(4X / ((1-X)² + Y²)) / 4`,  `atan2(2Y, (1-X)(1+X) - Y²) / 2`;

below `2^-28` they are `X` and `Y`, and from `2^500` up `X / |z|²` and `π/2`. The programs are
partial: they return NaN where a part of the argument is zero or not finite, `Y` is below `2^-990`,
`X = 1`, or the `atan2` does not decide; round-to-nearest's program takes over there
(`Mathri.Complex.orElse`). The proof is `Mathri.Complex.Atanh.F64.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Asin.F64.AnyMode.Fn
public import Mathri.Log1p.F64.AnyMode.NoFma.Inst

@[expose] public section

namespace Mathri.Complex.Atanh.F64.AnyMode

open Mathri.IR FloatLib.Floats
open Mathri.Complex.Asin.F64.AnyMode (atan2E nansE)

/-- The `log1p` of the real part: faithful in every directed mode. -/
def log1pFn : Fn1D := Mathri.Log1p.F64.AnyMode.NoFma.Inst.any "mathri_catanh_log1p"

/-- The parts between, on `X = v# 1`, `Y = v# 0`. -/
def midE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "D = (1 - X)^2 + Y^2, re = log1p(4 X / D) / 4") <|
  .let_ "d" (.sub64 (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "den" (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (v# 1)))
  (.let_ "q" (.div64 (.mul64 (.f64 0x4010000000000000) (v# 3)) (v# 0))
  (.let_ "re" (.mul64 (call1 log1pFn (v# 0)) (.f64 0x3fd0000000000000))
  (.note (.rem "im = atan2(2 Y, (1 - X)(1 + X) - Y^2) / 2") <|
  .let_ "m" (.sub64 (.mul64 (v# 3) (.add64 (.f64 0x3ff0000000000000) (v# 5))) (.mul64 (v# 4) (v# 4)))
  (.let_ "th" (atan2E (.add64 (v# 5) (v# 5)) (v# 0))
  (pairE (v# 2) (.mul64 (v# 0) (.f64 0x3fe0000000000000))))))))

/-- From `2^500` up, likewise: `h = max X Y`. -/
def hugeE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "from 2^500 up: re = X / |z|^2, scaled by h = max X Y, and im = pi / 2") <|
  .let_ "h" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1))
  (.let_ "a" (.div64 (v# 2) (v# 0))
  (.let_ "b" (.div64 (v# 2) (v# 1))
  (.let_ "den" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))
  (pairE (.div64 (.div64 (v# 2) (v# 0)) (v# 3)) (.f64 0x3ff921fb54442d18)))))

/-- The kernel: by `max X Y`. -/
def redE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "below 2^-28 atanh z is z") <|
  .let_ "top" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1))
  (.ite (.lt64 (v# 0) (.f64 0x3e30000000000000)) (pairE (v# 2) (v# 1))
    (.ite (.lt64 (v# 0) (.f64 0x5f30000000000000))
      (.call (ps := [.f64, .f64]) (params := ["ax", "ay"]) "mathri_catanh_mid" .dontCare midE
        (.tcons (v# 2) (.tcons (v# 1) .tnil)))
      (.call (ps := [.f64, .f64]) (params := ["ax", "ay"]) "mathri_catanh_huge" .dontCare hugeE
        (.tcons (v# 2) (.tcons (v# 1) .tnil)))))

/-- `X` is finite, nonzero and not 1, and `Y` is finite and `2^-990` or more; both nonnegative. -/
def okE {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.ult (.isub (.bits64 X) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.ite (.eq (.bits64 X) (.word 0x3ff0000000000000#64)) (.bconst false)
      (.ult (.isub (.bits64 Y) (.word 0x0210000000000000#64)) (.word 0x7de0000000000000#64)))
    (.bconst false)

/-- A program from the kernel on `X` and `Y`: `out` gets `[im, re, Y, X, y, x]`. -/
def withRedE (X : Exp [.f64, .f64] .f64) (Y : Exp [.f64, .f64, .f64] .f64)
    (out : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In the caller's rounding mode; NaN is undecided.") <|
  .let_ "ax" X
  (.let_ "ay" Y
  (.ite (.expect (okE (v# 1) (v# 0)) true)
    (.unpack (names := ["re", "im"]) (.call (ps := [.f64, .f64]) (params := ["ax", "ay"])
        "mathri_catanh_red" .dontCare redE (.tcons (v# 1) (.tcons (v# 0) .tnil))) out)
    nansE))

def atanhE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  withRedE (abs64E (v# 1)) (abs64E (v# 1))
    (pairE (sgE64 (v# 5) (v# 1)) (sgE64 (v# 4) (v# 0)))

/-- `atan z = -i atanh (i z)`: the parts of `atanh (|y| + i|x|)` exchanged. -/
def atanE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  withRedE (abs64E (v# 0)) (abs64E (v# 2))
    (pairE (sgE64 (v# 5) (v# 0)) (sgE64 (v# 4) (v# 1)))

def atanhAlt : Fn2DI := ⟨"mathri_catanh_pe4_any", atanhE⟩
def atanAlt : Fn2DI := ⟨"mathri_catan_pe4_any", atanE⟩

end Mathri.Complex.Atanh.F64.AnyMode

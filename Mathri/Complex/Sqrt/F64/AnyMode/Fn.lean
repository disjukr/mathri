/-
`csqrt_pe2` for the directed modes, in the caller's mode and without `hypot`. The parts are scaled by
`c`, a power of two that keeps their squares normal. The sum of the squares is summed with the parts
split in halves (`Mathri.F64.hi26`), so that it has one rounding; the larger part of the root of
`(h + |x|)/2`, `h` the root of that sum, then takes a Newton step, whose residual has the rounding
errors of `h + |x|` and of the root. What is left errs to the side of the rounding only, so that the
quotient `|y|/(2t)`, rounded the same way, errs no more than `t`. The proof is
`Mathri.Complex.Sqrt.F64.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Sqrt.F64.PE2.Fn
public import Mathri.Complex.Sqrt.Sign64
public import Mathri.Complex.Sqrt.Parts64
public import Mathri.F64.Hi26
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Complex.Sqrt

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 hi26 hi26IR)

/-! ## The programs -/

/-- One of three words by the size of `hi`: below `2^-400`, below `2^400`, or above. -/
def pick3E {Γ : List Ty} (hi : Exp Γ .f64) (u v w : ℕ) : Exp Γ .f64 :=
  .ite (.lt64 hi (.f64 0x26f0000000000000)) (.f64 u)
    (.ite (.lt64 hi (.f64 0x58f0000000000000)) (.f64 v) (.f64 w))

/-- The residual, for `e2 = v# 3`, `w = v# 2`, `th = v# 1` and `tl = v# 0`. -/
def residE : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .add64 (.sub64 (.sub64 (.sub64 (v# 2) (.mul64 (v# 1) (v# 1)))
      (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))) (.mul64 (v# 0) (v# 0)))
    (.mul64 (v# 3) (.f64 0x3fe0000000000000))

/-- The sum of the squares of `a = v# 1` and `b = v# 0`, one rounding from exact. -/
def sumE : Exp [.f64, .f64] .f64 :=
  .note (.rem "halves of 26 bits: the squares of the high ones are exact") <|
  .let_ "ah" (hi26IR (v# 1))
  (.let_ "bh" (hi26IR (v# 1))
  (.let_ "p" (.mul64 (v# 1) (v# 1))
  (.let_ "q" (.mul64 (v# 1) (v# 1))
  (.let_ "s1" (.add64 (v# 1) (v# 0))
  (.let_ "e" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.add64 (v# 1) (.add64 (v# 0)
    (.add64 (.mul64 (.sub64 (v# 7) (v# 5)) (.add64 (v# 7) (v# 5)))
      (.mul64 (.sub64 (v# 6) (v# 4)) (.add64 (v# 6) (v# 4)))))))))))

/-- The larger part of the root of `c·(x + iy)`, for `a = c·max(|x|, |y|)`, `b` of the other one and
`xc = c·|x|`. -/
def rootE : Exp [.f64, .f64, .f64] .f64 :=
  .let_ "s" (.call (ps := [.f64, .f64]) (params := ["a", "b"]) "mathri_csqrt_sum2" .dontCare sumE
    (.tcons (v# 2) (.tcons (v# 1) .tnil)))
  (.let_ "h" (.sqrt64 (v# 0))
  (.note (.rem "h is at least xc: then t - h is exact") <|
  .let_ "hm" (.ite (.lt64 (v# 0) (v# 2)) (v# 2) (v# 0))
  (.let_ "t" (.add64 (v# 0) (v# 3))
  (.let_ "e2" (.sub64 (v# 4) (.sub64 (v# 0) (v# 1)))
  (.let_ "w" (.mul64 (v# 1) (.f64 0x3fe0000000000000))
  (.let_ "t1" (.sqrt64 (v# 0))
  (.note (.rem "a Newton step: r is (h + xc)/2 - t1^2") <|
  .let_ "th" (hi26IR (v# 0))
  (.let_ "tl" (.sub64 (v# 1) (v# 0))
  (.let_ "r" (.call (ps := [.f64, .f64, .f64, .f64]) (params := ["e2", "w", "th", "tl"])
      "mathri_csqrt_resid" .dontCare residE
      (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  (.add64 (v# 3) (.div64 (v# 0)
    (.ite (.lt64 (.f64 0) (v# 3)) (.add64 (v# 3) (v# 3)) (.f64 0x3ff0000000000000)))))))))))))

/-- The larger and the smaller part of the root in magnitude, for `|x| = v# 1` and `|y| = v# 0`. -/
def partsAnyE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "hi" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1))
  (.let_ "lo" (.ite (.lt64 (v# 2) (v# 1)) (v# 2) (v# 1))
  (.note (.rem "scale by c: the squares are normal, and nothing overflows; d = 1/sqrt(c)") <|
  .let_ "c" (pick3E (v# 1) 0x6bb0000000000000 0x3ff0000000000000 0x1a70000000000000)
  (.let_ "d" (pick3E (v# 2) 0x2a10000000000000 0x3ff0000000000000 0x52b0000000000000)
  (.let_ "lc" (.mul64 (v# 2) (v# 1))
  (.note (.rem "a part below 2^-460 counts as zero beside the other") <|
  .let_ "b" (.ite (.lt64 (v# 0) (.f64 0x2330000000000000)) (.f64 0) (v# 0))
  (.let_ "a" (.mul64 (v# 5) (v# 3))
  (.let_ "xc" (.mul64 (v# 8) (v# 4))
  (.let_ "t0" (.call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "xc"]) "mathri_csqrt_root"
      .dontCare rootE (.tcons (v# 1) (.tcons (v# 2) (.tcons (v# 0) .tnil))))
  (.let_ "t" (abs64E (.mul64 (v# 0) (v# 5)))
  (pairE (v# 0) (abs64E (.div64 (v# 10) (dblE (v# 0))))))))))))))

/-- Both parts for finite `x = v# 1` and `y = v# 0`. -/
def mainAny : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x < 0 exchanges the parts; the imaginary part takes the sign of y") <|
  .unpack (names := ["t", "o"]) (.call (ps := [.f64, .f64]) (params := ["ax", "ay"])
      "mathri_csqrt_parts64_any" .dontCare partsAnyE
      (.tcons (abs64E (v# 1)) (.tcons (abs64E (v# 0)) .tnil)))
    (pairE (.ite (.lt64 (v# 3) (.f64 0)) (v# 0) (v# 1))
      (sgE64 (v# 2) (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0))))

def csqrtAlt : Fn2DI where
  name := "mathri_csqrt_pe2_any"
  body := .ite (bothFin64E (v# 1) (v# 0)) mainAny
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      "mathri_csqrt_special_any" .cold F64.PE2.specialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

end Mathri.Complex.Sqrt

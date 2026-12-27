/-
The program of `Mathri.Special.Rgamma.F64.P2.Any.anyFn` (apart, as compiling it takes seconds).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Fn
public import Mathri.F64.TwoProdM

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F64.P2.Any

open Mathri.IR Mathri.F64
open Mathri.Tgamma.F64.AnyMode.NoFma (ECtx kerIR overIR nanIR)

/-- `1/(q + o)`, on `[E, o, q]`. -/
def rinvIR : Exp ECtx .f64 :=
  .note (.rem "\n1/Gamma from q + o: y = 1/q, t = (1 - y*q) - y*o with y*q exact, y + y*t.") <|
  .let_ "y" (.div64 (.f64 0x3ff0000000000000) (v# 2)) <|
  .let_ "p" (.mul64 (v# 0) (v# 3)) <|
  .let_ "d" (dkPCall (v# 1) (v# 4) (v# 0)) <|
  .let_ "t" (.sub64 (.sub64 (.sub64 (.f64 0x3ff0000000000000) (v# 1)) (v# 0))
    (.mul64 (v# 2) (v# 4))) <|
  .add64 (v# 3) (.mul64 (v# 3) (v# 0))

/-- `|x| < 2^-60`. -/
def smallIR : Exp [.f64] .bool :=
  .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c30000000000000#64)

def anyFn : Fn1D := ⟨"mathri_rgamma_p2_any",
  .note (.rem "Below 2^-60, 1/Gamma(x) rounds as x does, within an ulp; from 256 on it is below") <|
  .note (.rem "the least subnormal.") <|
  .ite (.expect smallIR false) (v# 0) (.ite (.expect overIR false) (.f64 0) (kerIR rinvIR nanIR))⟩

end Mathri.Special.Rgamma.F64.P2.Any

/-
A fast path of `mathri_exp2m1_in` without FMA in the caller's rounding mode (`Mathri.TryIn`):
`Mathri.Expm1.bxTryIR` with the words and the kernel of this base.
-/
module

public import Mathri.Exp2m1.F64.AnyMode.NoFma.Fn
public import Mathri.Expm1.F64.AnyMode.NoFma.TryBase
public import Mathri.Exp2m1.Promise
public import Mathri.Promise.TryIn

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode.NoFma.Try

open Mathri.IR Mathri.Expm1 Mathri.Exp2m1.F64.AnyMode.NoFma

/-- The word of `1025`, from which `2^x - 1 >= 2^1024`. -/
def wOvf : BitVec 64 := 0x4090040000000000#64

/-- The program of `mathri_exp2m1_in` in the caller's mode, without FMA. -/
def tryFn : Fn1DI := ⟨"mathri_exp2m1_in", bxTryIR baseNf Mathri.Exp2.a2KerNfIR wOvf⟩

end Mathri.Exp2m1.F64.AnyMode.NoFma.Try

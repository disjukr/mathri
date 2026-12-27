/-
The base of `exp2m1` for the FMA-free programs of `Mathri.Expm1.F64.AnyMode.NoFma.Base`: the words of
`Mathri.Exp2m1.F64.AnyMode.base`, the squared path from `1000`, and `exp2`'s kernel of every mode without
FMA (`Mathri.Exp2.a2KerNf`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Exp2m1.F64.AnyMode.Ker
public import Mathri.Exp2.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp2.F64.AnyMode.NoFma.KerSpec

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode.NoFma

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats

/-- The words. -/
def baseNf : BaseNfW where
  toBaseW := Mathri.Exp2m1.F64.AnyMode.base
  wSq := 0x408f400000000000#64
  wTop := 0x408fffffffffffff#64

theorem kerNfIR_eval : KerEval Mathri.Exp2.a2KerNf Mathri.Exp2.a2KerNfIR :=
  fun m pool _ x ρ => Mathri.Exp2.a2KerNfIR_evalM m pool x ρ

/-- The faithful program of every mode, printed as `name`. -/
def anyNf (name : String) : Fn1D := bxNfFn baseNf Mathri.Exp2.a2KerNfIR name

/-- The correctly rounding program of every mode, printed as `name`. -/
def crNf (name : String) : Fn1D := bxNfCRFn baseNf Mathri.Exp2.a2KerNfIR name

end Mathri.Exp2m1.F64.AnyMode.NoFma

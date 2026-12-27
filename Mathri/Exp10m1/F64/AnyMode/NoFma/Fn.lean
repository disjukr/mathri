/-
The base of `exp10m1` for the FMA-free programs of `Mathri.Expm1.F64.AnyMode.NoFma.Base`: the words of
`Mathri.Exp10m1.F64.AnyMode.base`, the squared path from `300`, and `exp10`'s kernel of every mode without
FMA (`Mathri.Exp10.a10KerNf`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Exp10m1.F64.AnyMode.Ker
public import Mathri.Exp10.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp10.F64.AnyMode.NoFma.KerSpec

@[expose] public section

namespace Mathri.Exp10m1.F64.AnyMode.NoFma

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats

/-- The words. -/
def baseNf : BaseNfW where
  toBaseW := Mathri.Exp10m1.F64.AnyMode.base
  wSq := 0x4072c00000000000#64
  wTop := 0x40734413509f79fe#64

theorem kerNfIR_eval : KerEval Mathri.Exp10.a10KerNf Mathri.Exp10.a10KerNfIR :=
  fun m pool _ x ρ => Mathri.Exp10.a10KerNfIR_evalM m pool x ρ

/-- The faithful program of every mode, printed as `name`. -/
def anyNf (name : String) : Fn1D := bxNfFn baseNf Mathri.Exp10.a10KerNfIR name

/-- The correctly rounding program of every mode, printed as `name`. -/
def crNf (name : String) : Fn1D := bxNfCRFn baseNf Mathri.Exp10.a10KerNfIR name

end Mathri.Exp10m1.F64.AnyMode.NoFma

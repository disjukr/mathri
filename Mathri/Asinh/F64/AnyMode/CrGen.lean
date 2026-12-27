/-
The instances: the programs of `Mathri.Asinh.CrFn` on the tables of `log_cr`'s fast path.
-/
module

public import Mathri.Asinh.F64.AnyMode.CrFn
public import Mathri.Log.F64.CR.FastData

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.CrGen

open Mathri.Asinh Mathri.Log.F64.CR

/-- The word of `2·cE`. -/
def wCE2 : Nat := FastData.P.cE + 0x0010000000000000

def asinhCr : Mathri.IR.Fn1D := asmCrFn FastData.P wCE2 "mathri_asinh_cr_any"
def acoshCr : Mathri.IR.Fn1D := acmCrFn FastData.P wCE2 "mathri_acosh_cr_any"
def atanhCr : Mathri.IR.Fn1D := atmCrFn FastData.P wCE2 "mathri_atanh_cr_any"

end Mathri.Asinh.F64.AnyMode.CrGen

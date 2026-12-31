/-
`mathri_softmax2_p0`: the binary64 `softmax2` within one ulp, with no axiom
(`Mathri.Special.Softmax2.F64.sm2Fn_spec`), on the double-double kernel of the binary64 `exp2`, with FMA or
without (`Mathri.F64.FmaChoice`).
-/
module

public import Mathri.Special.Softmax2.F64.P0.Spec
public import Mathri.Exp2.F64.Inst
public import Mathri.Log2.F64.Dd.Cert

@[expose] public section

namespace Mathri.Special.Softmax2.F64.P0.Gen

open Mathri.F64 (FmaChoice)
open Mathri.Special.Softmax2 Mathri.Special.Softmax2.F64

set_option linter.concreteInstances false in
/-- The program, for both builds. -/
def gen [FmaChoice] (thm : String) : CertifiedSoftmax2 where
  fn := sm2Fn Exp2.F64.Data.W Log2.F64.Dd.Data.Q "mathri_softmax2_p0"
  p := 0
  theorem_ := "Mathri.Special.Softmax2.F64.P0.Gen." ++ thm
  sound := sm2Fn_spec Exp2.F64.Inst.inst Log2.ddQ_ok _

/-- With FMA. -/
def certified : CertifiedSoftmax2 := @gen .yes "certified"

/-- Without FMA. -/
def noFma : CertifiedSoftmax2 := @gen .no "noFma"

end Mathri.Special.Softmax2.F64.P0.Gen

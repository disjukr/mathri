/-
`mathri_cosm1_p0`: the binary64 `cos(x) - 1` within an ulp on every input, with no axiom: `certified` with
FMA, `noFma` without.
-/
module

public import Mathri.Special.Cosm1.F64.Fn

@[expose] public section

namespace Mathri.Special.Cosm1.F64.P0.Gen

open Mathri.F64

set_option linter.concreteInstances false

/-- The program of either build. -/
def gen [FmaChoice] (thm : String) : CertifiedCosm164 where
  fn := cdFn "mathri_cosm1_p0"
  p := 0
  theorem_ := "Mathri.Special.Cosm1.F64.P0.Gen." ++ thm
  sound := cdFn_spec _

/-- The certified function. -/
def certified : CertifiedCosm164 := @gen .yes "certified"

/-- Its FMA-free variant. -/
def noFma : CertifiedCosm164 := @gen .no "noFma"

end Mathri.Special.Cosm1.F64.P0.Gen

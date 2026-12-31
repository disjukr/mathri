/-
`mathri_sinc_p0`: the binary64 `sin(x)/x` within an ulp on every input, with no axiom: `certified` with
FMA, `noFma` without.
-/
module

public import Mathri.Special.Sinc.F64.Fn

@[expose] public section

namespace Mathri.Special.Sinc.F64.P0.Gen

open Mathri.F64

set_option linter.concreteInstances false

/-- The program of either build. -/
def gen [FmaChoice] (thm : String) : CertifiedSinc64 where
  fn := sdFn "mathri_sinc_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinc.F64.P0.Gen." ++ thm
  sound := sdFn_spec _

/-- The certified function. -/
def certified : CertifiedSinc64 := @gen .yes "certified"

/-- Its FMA-free variant. -/
def noFma : CertifiedSinc64 := @gen .no "noFma"

end Mathri.Special.Sinc.F64.P0.Gen
